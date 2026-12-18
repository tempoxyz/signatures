/- Reusable call, frame and byte-string rules for whole-image proofs. -/
import HarnessX86.Feed
import Janus.Amd64.RunRegions
import Janus.Amd64.TacticSSE

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 500000
set_option maxRecDepth 16000

theorem steps_link {p : Program} {s t : State} {n : Nat} (impl : List Segment)
    (h : Program.Steps p s n t) : Program.Steps (p.link impl) s n t := by
  induction h with
  | refl => exact .refl _
  | step hx hs hf he _ ih => exact .step hx hs (Program.fetch_link impl hf) he ih

theorem inImage {s : State} {dest : W64} {P : State → Prop}
    (h : ReachesRet program dest s P) : ReachesRet image dest s P := by
  obtain ⟨n,t,ht,pc,q⟩ := h
  exact ⟨n,t,steps_link rest (steps_link _ ht),pc,q⟩

theorem bind {s : State} {mid dest : W64} {P Q : State → Prop}
    (h : ReachesRet image mid s P)
    (k : ∀ t, t.rip = mid → t.mem.regions = s.mem.regions → P t →
      ReachesRet image dest t Q) : ReachesRet image dest s Q := by
  obtain ⟨n,t,ht,pc,q⟩ := h
  obtain ⟨n',u,hu,r,h'⟩ := k t pc ht.regions q
  exact ⟨n+n',u,ht.trans hu,r,h'⟩

theorem addrVal {a : Nat} {w : W64} (h : w = BitVec.ofNat 64 a) (ha : a < 2^64) :
    w.toNat = a := by rw [h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]

theorem bytes_frame {m m' : Memory} {rs : List (Nat × Nat)} (h : MemFrame m m' rs) (a n : Nat)
    (ho : Outside a n rs) : outBytes m' a n = outBytes m a n :=
  outBytes_congr (fun _ hi => bytes_of_frame h (ho.of_sub (by omega) (by omega)))

theorem sponge_frame {m m' : Memory} {rs : List (Nat × Nat)} (h : MemFrame m m' rs) (p : Nat)
    (ho : Outside p 208 rs) : sponge m' p = sponge m p := by
  unfold sponge
  rw [h.readLE _ _ (ho.of_sub (by omega) (by omega)),
      lanesAt_frame h p (fun _ _ => ho.of_sub (by omega) (by omega))]

theorem out_len (m : Memory) (a n : Nat) : (outBytes m a n).length = n := by simp [outBytes]

theorem out_join (m : Memory) (a n k : Nat) :
    outBytes m a (n+k) = outBytes m a n ++ outBytes m (a+n) k := by
  induction k with
  | zero => simp [outBytes]
  | succ k ih =>
    rw [← Nat.add_assoc, outBytes_succ, ih, outBytes_succ m (a+n), Nat.add_assoc, List.append_assoc]

def leBytes (x n : Nat) : Bytes :=
  (List.range n).map fun i => BitVec.ofNat 8 (x / 256 ^ i)

theorem out_store (m : Memory) (a n x : Nat) :
    outBytes (m.writeLE a n x) a n = leBytes x n := by
  apply List.map_congr_left
  intro i hi
  rw [bytes_writeLE_inside _ (by omega) (by have := List.mem_range.mp hi; omega), Nat.add_sub_cancel_left]

theorem out_stable (m : Memory) (a n x b k : Nat) (hd : b+k ≤ a ∨ a+n ≤ b) :
    outBytes (m.writeLE a n x) b k = outBytes m b k :=
  outBytes_congr (fun _ _ => bytes_writeLE_outside _ (by omega))

theorem out_read (m : Memory) (a n : Nat) : leBytes (m.readLE a n) n = outBytes m a n := by
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, show 256 ^ i = 2 ^ (8*i) by rw [Nat.pow_mul]]
  exact (Janus.Tactic.elem_readLE_8 m (a:=a) (by omega : i+1 ≤ n)).trans (readLE_one _ _)

theorem copy_frame (m : Memory) (d a n : Nat) : MemFrame m (copyMem m d a n) [(d,d+n)] := by
  refine ⟨?_, fun _ _ _ => rfl⟩
  rintro b k ⟨h,_⟩
  exact le_eq _ _ _ _ (fun x _ _ => ite_eq_right (by omega))

theorem copy_read (m : Memory) (d a n i k : Nat) (h : i+k ≤ n) :
    (copyMem m d a n).readLE (d+i) k = m.readLE (a+i) k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [readLE, readLE, Nat.add_assoc d, Nat.add_assoc a, ih (i+1) (by omega)]
    simp only [copyMem, ite_eq_left (by omega : d ≤ d+i ∧ d+i < d+n), Nat.add_sub_cancel_left]

theorem copy_sponge (m : Memory) (d a : Nat) : sponge (copyMem m d a 208) d = sponge m a := by
  unfold sponge
  refine Prod.ext ?_ (copy_read m d a 208 200 8 (by decide))
  change lanesAt (copyMem m d a 208) d = lanesAt m a
  apply arr_eq (lanesAt_size _ _) (lanesAt_size _ _)
  intro i hi
  rw [lanesAt_get _ _ hi,lanesAt_get _ _ hi,copy_read _ _ _ _ _ _ (by omega)]

theorem zeroPair (m : Memory) (a n k : Nat) :
    (m.writeLE (a+n) k 0).writeLE a n 0 = m.writeLE a (n+k) 0 := by
  refine mem_ext rfl (fun x => ?_)
  simp only [writeLE, Nat.zero_div]
  split <;> split <;> first | rfl | (split <;> first | rfl | omega) | omega

theorem init_sponge (m : Memory) (a : Nat) :
    sponge (m.writeLE a 208 0) a = Spec.Keccak.initial := by
  unfold sponge Spec.Keccak.initial
  refine Prod.ext ?_ ?_
  case refine_2 =>
    change (m.writeLE a 208 0).readLE (a+200) 8 = 0
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega), Nat.zero_div, Nat.zero_mod]
  change lanesAt (m.writeLE a 208 0) a = Array.replicate 25 0
  apply arr_eq (lanesAt_size _ _) (by simp)
  intro i hi
  rw [lanesAt_get _ _ hi, Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega), Nat.zero_div, Nat.zero_mod]
  simp [hi]

end HarnessX86.Process
