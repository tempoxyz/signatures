/- The common tail: clone the sponge, inject domain and padding, invoke
the permutation at its real call site and return the first n bytes. -/
import HarnessX86.HashCode
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem Hash.Code.clone_ok {c : Hash} (h : c.Code)
    (s : State) (sp : Nat) (pc : s.rip = BitVec.ofNat 64 c.clone)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp)
    (hlo : 0x230000 ≤ sp) (hs : sp + c.dst + 416 ≤ 2^47) (hal : sp%16=0)
    (hw : s.mem.accessible (sp-248) (248+c.dst+416) true)
    (hc : HasCopy s.mem) :
    ReachesRet image (BitVec.ofNat 64 c.padPc) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧
      MemFrame s.mem t.mem [(sp-8,sp+c.dst+416)] ∧
      sponge t.mem (sp+c.dst+208) = sponge s.mem (sp+c.dst) := by
  obtain ⟨_,_,_,_,_,_,_,hc',_⟩ := h.good
  have ac : s.mem.accessible (sp-8) 8 true := accessible_mono _ hw (by omega) (by omega)
  refine chain (h.clone s sp pc h4 (by omega) hs ac hc.1 hc.2) ?_
  rintro t pt ⟨t4,t7,t6,t2,st,mt⟩
  refine chain (copy_call s t sp (sp+c.dst+208) (sp+c.dst) c.cloned pt t4 t7 t6 t2 mt
    (by omega) (by omega) hc' (by omega) (by omega) (by omega) (by omega) (by omega)
    (accessible_mono _ hw (by omega) (by omega))
    (accessible_sub _ hw (by simp) (by omega) (by omega)) ac) ?_
  rintro u pu ⟨u4,su,fu,eu⟩
  refine (h.zero u sp pu u4 (by omega) hal
    (by rw [fu.accessible];exact accessible_mono _ hw (by omega) (by omega))).mono ?_
  rintro v ⟨rv,fv⟩
  refine ⟨by rw [rv,u4],?_,fu.trans fv (by simp; intros;omega),?_⟩
  · unfold saved;rw [rv];exact st.trans su
  · rw [sponge_frame fv _ (by simp),eu]

theorem Hash.Code.finish {c : Hash} (h : c.Code)
    (s : State) (sp d : Nat) (pc : s.rip = BitVec.ofNat 64 c.clone)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h3 : s.regs 3 = BitVec.ofNat 64 d)
    (hlo : 0x230000 ≤ sp) (hal : sp%16=0) (he : sp+c.dst+416 ≤ d) (hd : d+c.n ≤ 2^47)
    (hw : s.mem.accessible (sp-248) (248+c.dst+416) true)
    (ho : s.mem.accessible d c.n true) (hc : Tables s.mem)
    (hm : s.mem.readLE (sp+c.dst+200) 8 = c.pos) :
    ReachesRet image (BitVec.ofNat 64 c.ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ (c.n ≠ 16 → t.regs 5 = s.regs 5) ∧
      t.regs 13 = s.regs 13 ∧
      MemFrame s.mem t.mem [(sp-248,sp+c.dst+416),(d,d+c.n)] ∧
      outBytes t.mem d c.n = Spec.Keccak.squeeze (Spec.Keccak.finalize (sponge s.mem (sp+c.dst))) 0 c.n := by
  obtain ⟨_,hn,hpos,_,_,_,_,_,hret,hr⟩ := h.good
  refine bind (h.clone_ok s sp pc h4 hlo (by omega) hal hw hc.copy) ?_
  rintro t pt rt ⟨t4,st,ft,et⟩
  have g := hc.frame ft rt (by simp;omega)
  have ht : t.mem.accessible (sp-248) (248+c.dst+416) true := by rw [ft.accessible];exact hw
  have tp : t.mem.readLE (sp+c.dst+208+200) 8 = c.pos := (congrArg Prod.snd et).trans hm
  refine chain (h.pad t sp pt t4 (by omega) (by omega)
    (accessible_mono _ ht (by omega) (by omega)) (accessible_mono _ ht (by omega) (by omega)) tp) ?_
  rintro u pu ⟨u4,u7,u3,u5,u13,mu⟩
  refine chain (pad_call t u sp (sp+c.dst+208) c.pos c.out pu u4 u7 mu hr (Or.inr hret)
    (by omega) (by omega) (by omega) (accessible_mono _ ht (by omega) (by omega))
    (accessible_mono _ ht (by omega) (by omega)) g.data hpos tp) ?_
  rintro v pv ⟨v4,sv,fv,ev⟩
  have f : MemFrame s.mem v.mem [(sp-248,sp+c.dst+416)] := ft.trans fv (by simp;intros;omega)
  refine (h.output v sp d pv v4 (sv.r3.trans (u3.trans (st.r3.trans h3))) hal he hd
    (by rw [f.accessible];exact accessible_mono _ hw (by omega) (by omega))
    (by rw [f.accessible];exact ho)).mono ?_
  rintro w ⟨w4,w5,w13,fw,r⟩
  refine ⟨w4,fun h => (w5 h).trans (sv.r5.trans (u5.trans st.r5)),w13.trans
    (sv.r13.trans (u13.trans st.r13)),f.trans fw (by simp;intros;omega),?_⟩
  rw [r,← et,← ev,squeeze_get _ _ _ _ (by omega)]

end HarnessX86.Process
