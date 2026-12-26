/- Fold a WOTS endpoint into the running T_l sponge, for all
136 incoming positions, including a permutation just before loop exit. -/
import HarnessX86.Rate
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 510000
set_option maxRecDepth 16000

variable {l : ByteLoop} {ret : Nat}

def rateAreas (sp o : Nat) := [(sp-248,sp),(sp+o,sp+o+208)]

theorem RateCode.cross (c : RateCode l ret) (s : State) (sp i : Nat)
    (pc : s.rip = BitVec.ofNat 64 l.head) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (r15 : s.regs 15 = BitVec.ofNat 64 i) (r0 : s.regs 0 = 135) (hi : i < l.len)
    (lo : 0x230000 ≤ sp) (up : sp+l.dst+208 ≤ 2^47)
    (hw : s.mem.accessible (sp-248) (248+l.dst+208) true)
    (hm : s.mem.readLE (sp+l.dst+200) 8 = 135) (g : Tables s.mem) :
    ReachesRet image (BitVec.ofNat 64 l.latch) s fun t =>
      rateRegs s t ∧ t.regs 15 = s.regs 15 ∧ t.regs 0 = 0 ∧
      MemFrame s.mem t.mem (rateAreas sp l.dst) ∧ t.mem.readLE (sp+l.dst+200) 8 = 0 ∧
      sponge t.mem (sp+l.dst) = Spec.Keccak.feed (sponge s.mem (sp+l.dst)) (s.mem.bytes (sp+l.disp+i)) := by
  refine bind (c.last s sp i pc r4 r15 r0 hi (by omega) up hw hm) ?_
  rintro t pt rt ⟨t4,t7,t5,t3,t12,t13,t14,t15,mt⟩
  have ft : MemFrame s.mem t.mem (rateAreas sp l.dst) := by
    rw [mt]
    exact (feedAt_frame _ _ _ _ (by decide)).trans (memFrame_writeLE' _ _ _ _)
      (by simp [rateAreas];intros;omega)
  have gt := g.frame ft rt (by simp [rateAreas];omega)
  have ra : t.mem.readLE (sp-8) 8 = ret := by
    rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by have := c.live.2;omega)]
  refine chain (perm_call t sp (sp+l.dst) ret pt t4 t7 ra c.live.2 (Or.inr c.live.1)
    (by omega) (by omega) (by omega)
    (by rw [ft.accessible];exact accessible_mono _ hw (by omega) (by omega))
    (by rw [ft.accessible];exact accessible_mono _ hw (by omega) (by omega)) gt.data) ?_
  rintro u pu ⟨u4,su,fu,eu⟩
  have f : MemFrame s.mem u.mem (rateAreas sp l.dst) :=
    ft.trans fu (by simp [rateAreas]; intros; omega)
  refine (c.reset u sp pu u4 up
    (by rw [f.accessible];exact accessible_mono _ hw (by omega) (by omega))).mono ?_
  rintro v ⟨v0,v15,v8,v3,v4,v12,v13,v14,mv⟩
  refine ⟨⟨v3.trans (su.r3.trans t3),v4.trans (u4.trans r4.symm),v8.trans (su.r5.trans t5),
    v12.trans (su.r12.trans t12),v13.trans (su.r13.trans t13),v14.trans (su.r14.trans t14)⟩,
    v15.trans (su.r15.trans t15),v0,?_,?_,?_⟩
  · rw [mv];exact memFrame_write_in f _ _ _ (by simp [rateAreas];intros;omega)
  · rw [mv,readLE_writeLE_self,Nat.zero_mod]
  · simp only [sponge, Spec.Keccak.feed, hm, Nat.reduceAdd, ite_true]
    rw [mv,lanesAt_write_apart _ _ _ _ _ (by omega),readLE_writeLE_self,Nat.zero_mod,eu,mt,
        lanesAt_write_apart _ _ _ _ _ (by omega),feedAt,lanesAt_write_apart _ _ _ _ _ (by omega),
        lanes_xorAt _ _ _ _ (by decide)]
    all_goals rfl

theorem RateCode.one (c : RateCode l ret) (s : State) (sp i pos : Nat)
    (pc : s.rip = BitVec.ofNat 64 l.head) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (r15 : s.regs 15 = BitVec.ofNat 64 i) (r0 : s.regs 0 = BitVec.ofNat 64 pos)
    (hi : i < l.len) (hp : pos < 136)
    (lo : 0x230000 ≤ sp) (up : sp+l.dst+208 ≤ 2^47)
    (hw : s.mem.accessible (sp-248) (248+l.dst+208) true)
    (hm : s.mem.readLE (sp+l.dst+200) 8 = pos) (g : Tables s.mem) :
    ReachesRet image (BitVec.ofNat 64 l.latch) s fun t =>
      rateRegs s t ∧ t.regs 15 = s.regs 15 ∧
      t.regs 0 = BitVec.ofNat 64 (t.mem.readLE (sp+l.dst+200) 8) ∧
      MemFrame s.mem t.mem (rateAreas sp l.dst) ∧ t.mem.readLE (sp+l.dst+200) 8 < 136 ∧
      sponge t.mem (sp+l.dst) = Spec.Keccak.feed (sponge s.mem (sp+l.dst)) (s.mem.bytes (sp+l.disp+i)) := by
  by_cases e : pos = 135
  · rw [e] at hm r0
    refine (c.cross s sp i pc r4 r15 r0 hi lo up hw hm g).mono ?_
    rintro t ⟨r,t15,t0,f,tp,et⟩
    exact ⟨r,t15,by rw [t0,tp];rfl,f,by omega,et⟩
  have sep := c.apart
  refine (c.body s sp sp i pos pc r4 (by rw [c.src,r4]) (by rw [c.reg,r15]) r0 hi
    (by omega) up (by omega) (accessible_mono _ hw (by omega) (by omega))
    (accessible_sub _ hw (by simp) (by omega) (by omega)) hm).mono ?_
  rintro t ⟨t0,ti,rt,mt⟩
  rw [c.reg] at ti rt
  have hp' : t.mem.readLE (sp+l.dst+200) 8 = pos+1 := by
    rw [mt,feedAt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  refine ⟨rt.rate,ti,by rw [hp',t0],?_,by omega,?_⟩
  · rw [mt]
    exact (feedAt_frame _ _ _ _ (by omega)).mono (fun _ _ h => h.2)
  · rw [mt,feedAt_ok _ _ _ _ (by omega) hm]


theorem RateCode.loop (c : RateCode l ret) (sp : Nat)
    (lo : 0x230000 ≤ sp) (up : sp+l.dst+208 ≤ 2^47) (k : Nat) :
    ∀ (s : State) (i : Nat), i+k = l.len →
      s.rip = BitVec.ofNat 64 (if i=l.len then l.done else l.head) →
      s.regs 4 = BitVec.ofNat 64 sp → s.regs 15 = BitVec.ofNat 64 i →
      s.regs 0 = BitVec.ofNat 64 (s.mem.readLE (sp+l.dst+200) 8) →
      s.mem.readLE (sp+l.dst+200) 8 < 136 →
      s.mem.accessible (sp-248) (248+l.dst+208) true → Tables s.mem →
      ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
        rateRegs s t ∧ MemFrame s.mem t.mem (rateAreas sp l.dst) ∧
        t.mem.readLE (sp+l.dst+200) 8 < 136 ∧
        sponge t.mem (sp+l.dst) = (outBytes s.mem (sp+l.disp+i) k).foldl Spec.Keccak.feed
          (sponge s.mem (sp+l.dst)) := by
  induction k with
  | zero =>
    intro s i hi pc _ _ _ hp _ _
    rw [ite_eq_left (by omega : i = l.len)] at pc
    exact ReachesRet.done pc ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, MemFrame.refl _ _, hp,rfl⟩
  | succ k ih =>
    intro s i hi pc r4 r15 r0 hp hw g
    rw [ite_eq_right (by omega : i ≠ l.len)] at pc
    refine bind (c.one s sp i _ pc r4 r15 r0 (by omega) hp lo up hw rfl g) ?_
    rintro t pt rt ⟨st,t15,t0,ft,tp,et⟩
    have gt := g.frame ft rt (by simp [rateAreas];omega)
    refine bind (c.latch t i pt (by rw [c.reg,t15,r15]) (by omega)) ?_
    rintro u pu _ ⟨u0,ui,su,mu⟩
    rw [c.reg] at ui su
    have ru := st.trans su.rate
    refine (ih u (i+1) (by omega) pu (ru.2.1.trans r4) ui (by rw [u0,t0,mu])
      (by rw [mu];exact tp) (by rw [mu,ft.accessible];exact hw) (by rw [mu];exact gt)).mono ?_
    rintro v ⟨sv,fv,vp,ev⟩
    rw [mu] at fv ev
    refine ⟨ru.trans sv,ft.trans fv (fun _ _ h => ⟨h,h⟩),vp,?_⟩
    have sep := c.apart
    rw [ev,et,bytes_frame ft _ _ (by simp [rateAreas];omega),out_cons,List.foldl_cons,Nat.add_assoc (sp+l.disp) i]

theorem RateCode.run (c : RateCode l ret) (s : State) (sp : Nat)
    (pc : s.rip = BitVec.ofNat 64 l.head) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (r15 : s.regs 15 = 0) (r0 : s.regs 0 = BitVec.ofNat 64 (s.mem.readLE (sp+l.dst+200) 8))
    (hp : s.mem.readLE (sp+l.dst+200) 8 < 136)
    (lo : 0x230000 ≤ sp) (up : sp+l.dst+208 ≤ 2^47)
    (hw : s.mem.accessible (sp-248) (248+l.dst+208) true) (g : Tables s.mem) :
    ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
      rateRegs s t ∧ MemFrame s.mem t.mem (rateAreas sp l.dst) ∧
      t.mem.readLE (sp+l.dst+200) 8 < 136 ∧
      sponge t.mem (sp+l.dst) =
        (outBytes s.mem (sp+l.disp) l.len).foldl Spec.Keccak.feed (sponge s.mem (sp+l.dst)) :=
  c.loop sp lo up l.len s 0 (Nat.zero_add _) (by rw [ite_eq_right (Ne.symm (Nat.ne_of_gt c.len))];exact pc)
    r4 r15 r0 hp hw g

end HarnessX86.Process
