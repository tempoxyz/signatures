import Parallel.CachePowerReadback

namespace ParallelCached.ArmReadback

/-- Explicit data-memory events, projected at the footprint used for rf and co.
    The two acquire classes are A (LDAR) and Q (LDAPR/LDAPUR). -/
structure Events (E : Type) where
  thread : E → Nat
  po : E → E → Prop
  rf : E → E → Prop
  co : E → E → Prop
  sameLoc : E → E → Prop
  mem : E → Prop
  write : E → Prop
  read : E → Prop
  release : E → Prop
  acquire : E → Prop

variable {E : Type} (m : Events E)

def Fr (r w : E) := r≠w ∧ ∃ s, m.rf s r ∧ m.co s w

/-- Inclusion fragment of herdtools7 7.58 aarch64.cat's ob. The first
    two constructors are bob, the others are Exp-obs with the identity
    alternative for sca-class?. -/
inductive Edge : E → E → Prop where
  | toRelease : m.mem a → m.po a b → m.release b → Edge a b
  | fromAcquire : m.acquire a → m.po a b → m.mem b → Edge a b
  | observedRF : m.mem a → m.rf a b → m.thread a≠m.thread b → m.mem b → Edge a b
  | observedCA : m.mem a → (Fr m a b ∨ m.co a b) → m.thread a≠m.thread b → m.mem b → Edge a b

abbrev Ordered := Relation.TransGen (Edge m)

/-- Restrictions of external and coWR-Exp to the represented explicit accesses. -/
structure Legal : Prop where
  externalOrder : ∀ a, ¬Ordered m a a
  internalWR : ∀ w r, m.write w → m.po w r → m.sameLoc w r → m.read r →
    m.thread r=m.thread w → Fr m r w → False

theorem caller_fresh (legal : Legal m) (write : m.write w) (po : m.po w r)
    (loc : m.sameLoc w r) (read : m.read r) (localRead : m.thread r=m.thread w)
    (distinct : r≠w) (source : m.rf s r) : ¬m.co s w := by
  intro stale
  exact legal.internalWR w r write po loc read localRead ⟨distinct,s,source,stale⟩

/-- A later retirement from a different helper follows the first by external
    co. If it is the same helper, its own release orders the payload directly.
    This includes the case in which the helper is itself the final retiree. -/
theorem helper_fresh (legal : Legal m)
    (store : m.mem w) (decMem : m.mem dec) (finalMem : m.mem final) (joinMem : m.mem join)
    (read : m.mem r) (releaseDec : m.release dec) (releaseFinal : m.release final)
    (storeDec : m.po w dec)
    (retire : m.po w final ∨ (m.co dec final ∧ m.thread dec≠m.thread final))
    (terminal : m.rf final join) (externalJoin : m.thread final≠m.thread join)
    (acquire : m.acquire join) (readAfter : m.po join r) (externalRead : m.thread r≠m.thread w)
    (source : m.rf s r) : ¬m.co s w := by
  intro stale
  have path : Ordered m w final := by
    rcases retire with last|⟨co,other⟩
    · exact .single (.toRelease store last releaseFinal)
    · exact (Relation.TransGen.single (Edge.toRelease store storeDec releaseDec)).tail
        (.observedCA decMem (.inr co) other finalMem)
  have diff : r≠w := fun eq => externalRead (congrArg m.thread eq)
  exact legal.externalOrder w (((path.tail (.observedRF finalMem terminal externalJoin joinMem)).tail
    (.fromAcquire acquire readAfter read)).tail (.observedCA read (.inl ⟨diff,s,source,stale⟩) externalRead store))

/-- Native classification of the data and counter observations. The two
    models share their program order, reads-from and coherence orders.
    Classification refers only to readbacks and to the retirement history. -/
structure Projection {E : Type} (source : RC11.Events E) extends Events E where
  legal : Legal toEvents
  po_eq : toEvents.po = source.po
  rf_eq : toEvents.rf = source.rf
  co_eq : toEvents.co = source.co
  po_thread : ∀ {a b}, po a b → thread a=thread b
/-- Classification of the specific retiring helper instructions and the
    guard load for this pool invocation. -/
def GuardEvents {src : RC11.Events E} (p : Projection src) (g : RC11.Guard src.candidate n) :=
  match g with
  | .direct => True
  | .joined dec _ final join _ _ _ _ _ _ =>
    p.mem final ∧ p.release final ∧ p.thread final≠p.thread join ∧ p.acquire join ∧ p.mem join ∧
    ∀ h, p.mem (dec h) ∧ p.release (dec h) ∧ p.thread (dec h)≠p.thread join ∧
      (dec h=final ∨ p.po (dec h) final ∨ (p.co (dec h) final ∧ p.thread (dec h)≠p.thread final))

theorem Projection.after_guard {src : RC11.Events E} (p : Projection src)
    {loc : RC11.Location src.candidate} (rd : RC11.Read src.candidate loc)
    (store : loc.modified t) (w : p.write (loc.event t)) (wm : p.mem (loc.event t))
    (r : p.read rd.event) (rm : p.mem rd.event) (addr : p.sameLoc (loc.event t) rd.event)
    (g : RC11.Guard src.candidate n) (binding : GuardEvents p g)
    (trans : ∀ {a b c}, src.po a b → src.po b c → src.po a c)
    (path : g.ordered (loc.event t) rd.event) : t≤rd.source := by
  apply Nat.le_of_not_gt
  intro stale
  have rf : p.rf (loc.event rd.source) rd.event := p.rf_eq ▸ rd.readsFrom
  have co : p.co (loc.event rd.source) (loc.event t) := p.co_eq ▸ loc.order _ _ rd.valid store stale
  rcases path with before|helper
  · have po : p.po (loc.event t) rd.event := p.po_eq ▸ before
    exact caller_fresh p.toEvents p.legal w po addr r (p.po_thread po).symm (rd.distinct t store) rf co
  cases g with
  | direct => contradiction
  | joined dec history final join retired member atomic rel terminal acq =>
    obtain ⟨h,before,afterJoin⟩ := helper
    obtain ⟨fm,fl,other,aq,jm,workers⟩ := binding
    obtain ⟨dm,dl,different,order⟩ := workers h
    have po : p.po (loc.event t) (dec h) := p.po_eq ▸ before
    have joined : p.rf final join := p.rf_eq ▸ terminal
    have after : p.po join rd.event := p.po_eq ▸ afterJoin
    have retire : p.po (loc.event t) final ∨ (p.co (dec h) final ∧ p.thread (dec h)≠p.thread final) := by
      rcases order with eq|later|external
      · exact .inl (eq ▸ po)
      · apply Or.inl
        rw [p.po_eq] at later ⊢
        exact trans before later
      · exact .inr external
    have externalRead : p.thread rd.event ≠ p.thread (loc.event t) := fun eq =>
      different ((p.po_thread po).symm.trans (eq.symm.trans (p.po_thread after).symm))
    exact helper_fresh p.toEvents p.legal wm dm fm jm rm dl fl po retire joined other aq after externalRead rf co

/-- Source and target alternatives for the same readback interface. -/
inductive Visibility (src : RC11.Events E) (g : RC11.Guard src.candidate n) : Type where
  | rc11 (legal : src.coherence1)
  | arm (p : Projection src) (binding : GuardEvents p g)
  | power (p : ParallelCached.PowerReadback.Projection src) (binding : ParallelCached.PowerReadback.GuardEvents p g)

def Visibility.access {src : RC11.Events E} {g : RC11.Guard src.candidate n}
    (v : Visibility src g) (w r : E) : Prop :=
  match v with
  | .power p _ => ParallelCached.PowerReadback.Access p g w r
  | .rc11 _ => True
  | .arm p _ => p.write w ∧ p.mem w ∧ p.read r ∧ p.mem r ∧ p.sameLoc w r

theorem Visibility.after_guard {src : RC11.Events E} {g : RC11.Guard src.candidate n}
    (v : Visibility src g) {loc : RC11.Location src.candidate} (rd : RC11.Read src.candidate loc)
    (store : loc.modified t) (access : v.access (loc.event t) rd.event)
    (trans : ∀ {a b c}, src.po a b → src.po b c → src.po a c)
    (path : g.ordered (loc.event t) rd.event) : t≤rd.source := by
  cases v with
  | power p binding => exact p.after_guard rd store g binding access path
  | rc11 legal => exact rd.after_publication _ (src.fragment_coherent legal) store (g.publication path)
  | arm p binding =>
    obtain ⟨w,wm,r,rm,addr⟩ := access
    exact p.after_guard rd store w wm r rm addr g binding trans path

end ParallelCached.ArmReadback
