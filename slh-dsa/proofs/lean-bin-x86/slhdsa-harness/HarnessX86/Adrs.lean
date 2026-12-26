/- The serialized ADRS and the corresponding 28 bytes in Rust's layout. -/
import HarnessX86.Encode
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

open Janus.Arm64 (revBytesNat)

def adrs (m : Memory) (a : Nat) : Spec.Adrs :=
  ⟨m.readLE (a+8) 4, m.readLE a 8, m.readLE (a+12) 4, m.readLE (a+16) 4,
   m.readLE (a+20) 4, m.readLE (a+24) 4⟩

theorem adrs_frame {m m' : Memory} {rs : List (Nat × Nat)} (h : MemFrame m m' rs) (a : Nat)
    (ho : Outside a 28 rs) : adrs m' a = adrs m a := by
  unfold adrs
  repeat rw [h.readLE _ _ (ho.of_sub (by omega) (by omega))]

def enc (m : Memory) (sp a : Nat) : Memory :=
  (((m.writeLE sp 4 (revBytesNat 4 (m.readLE (a+8) 4 % 2^32) % 2^32)).writeLE (sp+4) 4 0).writeLE
    (sp+8) 8 (revBytesNat 8 (m.readLE a 8))).writeLE (sp+16) 16 (pack4 (m.readLE (a+12) 16))

theorem enc_frame (m : Memory) (sp a : Nat) : MemFrame m (enc m sp a) [(sp,sp+32)] := by
  unfold enc
  repeat apply memFrame_write_in _ _ _ _ (by simp; intros; omega)
  exact MemFrame.refl _ _

theorem enc_ok (m : Memory) (sp a : Nat) : outBytes (enc m sp a) sp 32 = (adrs m a).bytes := by
  unfold enc adrs Spec.Adrs.bytes
  simp only
  have h : m.readLE (a+8) 4 < 2^32 := readLE_lt _ _ _
  have r : revBytesNat 4 (m.readLE (a+8) 4) < 2^32 := rev_bound _ _
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt r,toByte64 _ (readLE_lt _ _ _)]
  rw [out_join _ sp 16 16, out_store, out_stable _ _ _ _ _ _ (by omega),
      out_join _ sp 8 8, out_store, out_stable _ _ _ _ _ _ (by omega),
      out_join _ sp 4 4, out_store, out_stable _ _ _ _ _ _ (by omega),out_store,
      leBytes_rev,leBytes_rev,pack_bytes]
  simp only [Nat.add_assoc,Nat.reduceAdd,List.append_assoc]

end HarnessX86.Process
