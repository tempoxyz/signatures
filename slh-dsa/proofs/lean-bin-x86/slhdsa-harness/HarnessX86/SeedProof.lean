/- Composition of both absorption loops with the copy out and return. -/
import HarnessX86.SeedCode
import HarnessX86.Seed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


def mix (bs : Bytes) := bs.foldl Spec.Keccak.feed Spec.Keccak.initial

theorem start_first {p n : Nat} (h : SeedCode p n) (hn : 0 < n) (hu : n ≤ 32)
    (s : State) (sp seed : Nat) (pc : s.rip = BitVec.ofNat 64 p)
    (r4 : s.regs 4 = BitVec.ofNat 64 (sp+280)) (r6 : s.regs 6 = BitVec.ofNat 64 seed)
    (hs : sp + 288 ≤ 2^47) (hal : sp % 16 = 0) (ha : seed + n ≤ 2^47)
    (hd : seed+n ≤ sp ∨ sp+288 ≤ seed)
    (hw : s.mem.accessible sp 288 true) (hr : s.mem.accessible seed n false) :
    ReachesRet image (BitVec.ofNat 64 (p+0xf0)) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 14 = s.regs 2 ∧ t.regs 3 = s.regs 7 ∧
      t.regs 5 = s.regs 5 ∧ t.regs 0 = BitVec.ofNat 64 n ∧
      slots s t.mem (sp+240) spillStart ∧ MemFrame s.mem t.mem [(sp+32,sp+280)] ∧
      t.mem.readLE (sp+232) 8 = n ∧ sponge t.mem (sp+32) = mix (outBytes s.mem seed n) := by
  refine chain (h.pro s pc sp r4 hs hw hal) ?_
  rintro t pt ⟨t4,t14,t15,t3,t5,t13,t0,mt⟩
  rw [zeroBlocks_ok] at mt
  have sf : MemFrame (spill s (sp+240) spillStart) t.mem [(sp+32,sp+240)] := by
    rw [mt]
    exact memFrame_writeLE' _ _ _ _
  have f : MemFrame s.mem t.mem [(sp+32,sp+280)] :=
    (spill_frame s (sp+240) spillStart).trans sf (by simp [spillStart]; intros; omega)
  have eq : sponge t.mem (sp+32) = Spec.Keccak.initial := by
    rw [mt]; exact init_sponge _ _
  have r : t.mem.readLE (sp+232) 8 = 0 := congrArg Prod.snd eq
  have hr' : t.mem.accessible (seed+0) n false := by rw [f.accessible]; exact hr
  have hw' : t.mem.accessible (sp+32) 208 true := by
    rw [f.accessible]
    exact accessible_mono _ hw (by omega) (by omega)
  refine (shortLoop (seedLoop p n) h.first h.next (by simp) (by simp) (by simp) hn
    t sp seed 0 pt t4 (t15.trans r6) t13 t0 (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega)
    hw' hr' r).mono ?_
  rintro u ⟨u0,_,hu',fu,up,eu⟩
  simp only [Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at u0 hu' fu up eu
  refine ⟨(hu' 4 (by decide) (by decide)).trans t4,(hu' 14 (by decide) (by decide)).trans t14,
    (hu' 3 (by decide) (by decide)).trans t3,(hu' 5 (by decide) (by decide)).trans t5,u0,
    ((spill_ok s _ _).frame sf (by simp [spillStart])).frame fu (by simp [spillStart]),
    f.trans fu (by simp; intros; omega),up,?_⟩
  rw [eu,eq,bytes_frame f seed n (by simp; omega)]
  rfl


theorem start_absorb {p n : Nat} (h : SeedCode p n) (hn : 0 < n) (hu : n ≤ 32)
    (s : State) (sp seed a : Nat) (pc : s.rip = BitVec.ofNat 64 p)
    (r4 : s.regs 4 = BitVec.ofNat 64 (sp+280)) (r6 : s.regs 6 = BitVec.ofNat 64 seed)
    (r2 : s.regs 2 = BitVec.ofNat 64 a) (hs : sp + 288 ≤ 2^47) (hal : sp % 16 = 0)
    (ha : seed + n ≤ 2^47) (hb : a + 28 ≤ 2^47)
    (hd : seed+n ≤ sp ∨ sp+288 ≤ seed) (he : a+28 ≤ sp ∨ sp+288 ≤ a)
    (hw : s.mem.accessible sp 288 true) (hr : s.mem.accessible seed n false)
    (hrb : s.mem.accessible a 28 false) :
    ReachesRet image (BitVec.ofNat 64 (p+0x1ac)) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 3 = s.regs 7 ∧ t.regs 5 = s.regs 5 ∧
      slots s t.mem (sp+240) spillStart ∧ MemFrame s.mem t.mem [(sp,sp+280)] ∧
      t.mem.readLE (sp+232) 8 = n+32 ∧
      sponge t.mem (sp+32) = mix (outBytes s.mem seed n ++ (adrs s.mem a).bytes) := by
  refine chain (start_first h hn hu s sp seed pc r4 r6 hs hal ha hd hw hr) ?_
  rintro t pt ⟨t4,t14,t3,t5,t0,st,ft,tp,et⟩
  have ht : t.mem.accessible sp 32 true := by
    rw [ft.accessible]; exact accessible_mono _ hw (by omega) (by omega)
  refine chain (h.addr t pt sp a t4 (by omega) (t14.trans r2) hb ht (by rw [ft.accessible];exact hrb)
    (by omega)) ?_
  rintro u pu ⟨u4,u0,u15,u3,u5,um⟩
  have fu : MemFrame t.mem u.mem [(sp,sp+32)] := by rw [um]; exact enc_frame _ _ _
  have hu' : u.mem.accessible (sp+32) 208 true := by
    rw [fu.accessible,ft.accessible]; exact accessible_mono _ hw (by omega) (by omega)
  have hp : u.mem.readLE (sp+232) 8 = n := (fu.readLE _ _ (by simp)).trans tp
  have hbs : outBytes u.mem sp 32 = (adrs s.mem a).bytes := by
    rw [um,enc_ok,adrs_frame ft a (by simp;omega)]
  refine (shortLoop (addrLoop p) h.second h.last (by simp) (by simp) (by simp) (by simp)
    u sp sp n pu u4 u4 u15 (u0.trans t0) (by simp;omega) (by simp;omega)
    (by simp;omega) (by simp)
    hu' (by rw [fu.accessible]; exact accessible_read_of_write _ ht) hp).mono ?_
  rintro v ⟨_,_,hv,fv,vp,ev⟩
  simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at hv fv vp ev
  refine ⟨(hv 4 (by decide) (by decide)).trans u4,(hv 3 (by decide) (by decide)).trans (u3.trans t3),
    (hv 5 (by decide) (by decide)).trans (u5.trans t5),
    (st.frame fu (by simp)).frame fv (by simp),?_,vp,?_⟩
  · have f : MemFrame s.mem u.mem [(sp,sp+280)] := ft.trans fu (by simp; intros;omega)
    exact f.trans fv (by simp;intros;omega)
  · rw [ev,hbs,sponge_frame fu _ (by simp),et]
    unfold mix
    rw [List.foldl_append]

/-- `sp` is the caller's stack pointer before CALL. The proof consumes
the real return slot and uses exactly the live GOT word at 0x227da0. -/
def SeedCorrect (p n : Nat) : Prop :=
  ∀ (s : State) (sp d seed a ret : Nat),
    s.rip = BitVec.ofNat 64 p → s.regs 4 = BitVec.ofNat 64 (sp-8) →
    s.regs 7 = BitVec.ofNat 64 d → s.regs 6 = BitVec.ofNat 64 seed →
    s.regs 2 = BitVec.ofNat 64 a → s.mem.readLE (sp-8) 8 = ret →
    ret < 2^47 → 0x230000 ≤ sp → sp ≤ 2^47 → sp % 16 = 0 →
    sp ≤ d → d + 208 ≤ 2^47 → seed + n ≤ 2^47 → a + 28 ≤ 2^47 →
    (seed+n ≤ sp-296 ∨ sp ≤ seed) → (a+28 ≤ sp-296 ∨ sp ≤ a) →
    s.mem.accessible (sp-296) 296 true → s.mem.accessible d 208 true →
    s.mem.accessible seed n false → s.mem.accessible a 28 false → HasCopy s.mem →
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧
      MemFrame s.mem t.mem [(sp-296,sp),(d,d+208)] ∧
      t.mem.readLE (d+200) 8 = n+32 ∧
      sponge t.mem d = mix (outBytes s.mem seed n ++ (adrs s.mem a).bytes)

theorem start_ok {p n : Nat} (h : SeedCode p n) (hn : 0 < n) (hu : n ≤ 32)
    (hp : p + 0x1bf < 2^47) : SeedCorrect p n := by
  intro s sp d seed a ret pc r4 r7 r6 r2 ra hret hlo hs hal hd hd' ha hb hsd had hw hwd hr hrb hc
  let z := sp-288
  have zz : z+288 = sp := by unfold z; omega
  have e4 : s.regs 4 = BitVec.ofNat 64 (z+280) := by rw [r4,show z+280 = sp-8 by omega]
  have hw' := accessible_mono _ hw (b:=z) (k:=288) (by omega) (by omega)
  refine chain (start_absorb h hn hu s z seed a pc e4 r6 r2 (by omega) (by omega)
    ha hb (by omega) (by omega) hw' hr hrb) ?_
  rintro t pt ⟨t4,t3,t5,st,ft,tp,et⟩
  have ht : t.mem.accessible (z-8) 8 true := by
    rw [ft.accessible]; exact accessible_mono _ hw (by omega) (by omega)
  have g := hc.frame ft (by simp;omega)
  refine chain (h.clone t pt z t4 (by omega) (by omega) ht g.1 g.2) ?_
  rintro u pu ⟨u4,u7,u2,u6,su,mu⟩
  refine chain (copy_call t u z d (z+32) (p+0x1bf) pu u4 (u7.trans (t3.trans r7)) u6 u2 mu
    (by omega) (by omega) hp hd' (by omega) (by omega) (by omega) (by omega)
    (by rw [ft.accessible];exact hwd)
    (by rw [ft.accessible];exact accessible_sub _ hw' (by simp) (by omega) (by omega)) ht) ?_
  rintro v pv ⟨v4,sv,fv,ev⟩
  have f : MemFrame s.mem v.mem [(sp-296,sp-8),(d,d+208)] :=
    ft.trans fv (by simp; intros; omega)
  have er : v.mem.readLE (z+280) 8 = ret := by
    rw [f.readLE _ _ (by simp;omega),show z+280 = sp-8 by omega,ra]
  have eu : v.mem.readLE (d+200) 8 = n+32 := (congrArg Prod.snd ev).trans tp
  refine (h.ret s v z ret pv v4 (by omega) hret (by rw [f.accessible];exact hw') er
    (st.frame fv (by simp [spillStart];omega)) ((su.trans sv).r5.trans t5)).mono ?_
  rintro w ⟨w4,sw,mw⟩
  rw [mw]
  rw [zz] at w4
  exact ⟨w4,sw,f.mono (by simp;intros;omega),eu,ev.trans et⟩

theorem start16_correct : SeedCorrect 0x21c200 16 := start_ok codeStart16 (by decide) (by decide) (by decide)
theorem start24_correct : SeedCorrect 0x21fa20 24 := start_ok codeStart24 (by decide) (by decide) (by decide)
theorem start32_correct : SeedCorrect 0x2232d0 32 := start_ok codeStart32 (by decide) (by decide) (by decide)
