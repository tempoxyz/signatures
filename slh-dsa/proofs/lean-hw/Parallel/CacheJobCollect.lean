import Mathlib.Data.List.Perm.Basic

/-! Byte preservation for the cached queue's in-place `Vec` collection. -/

namespace ParallelCached.JobCollect

abbrev Memory (α : Type) := Nat → α

/-- The emitted memmove reads the full source range from the old buffer. -/
def move (mem : Memory α) (dst src size : Nat) : Memory α := fun byte =>
  if dst ≤ byte ∧ byte < dst + size then mem (src + (byte - dst)) else mem byte

def collect (job : Nat) (mem : Memory α) : Nat → Nat → Memory α
  | _, 0 => mem
  | i, count + 1 =>
    collect job (move mem (i * job) (i * (job + 8) + 8) job) (i + 1) count

def Copied (initial current : Memory α) (job cursor : Nat) : Prop :=
  ∀ i b, i < cursor → b < job → current (i * job + b) = initial (i * (job + 8) + 8 + b)

def Unread (initial current : Memory α) (job cursor : Nat) : Prop :=
  ∀ byte, cursor * (job + 8) ≤ byte → current byte = initial byte

private theorem one (initial current : Memory α) (job i : Nat)
    (copied : Copied initial current job i) (unread : Unread initial current job i) :
    let next := move current (i * job) (i * (job + 8) + 8) job
    Copied initial next job (i + 1) ∧ Unread initial next job (i + 1) := by
  constructor
  · intro k b hk hb
    by_cases eq : k = i
    · subst k
      simp only [move]
      have hit : i * job ≤ i * job + b ∧ i * job + b < i * job + job := by omega
      rw [ite_eq_left hit, Nat.add_sub_cancel_left]
      exact unread _ (by omega)
    · have before : k * job + b < i * job := by
        calc k * job + b < (k + 1) * job := by rw [Nat.add_mul]; omega
        _ ≤ i * job := Nat.mul_le_mul_right _ (by omega)
      simp [move, Nat.not_le.mpr before, copied k b (by omega) hb]
  · intro byte live
    have endWrite : i * job + job ≤ byte := by
      rw [Nat.add_mul, Nat.mul_add] at live
      omega
    simp [move, Nat.not_lt.mpr endWrite, unread byte (by
      rw [Nat.add_mul] at live
      omega)]

private theorem finish (initial current : Memory α) (job i count : Nat)
    (copied : Copied initial current job i) (unread : Unread initial current job i) :
    Copied initial (collect job current i count) job (i + count) ∧
      Unread initial (collect job current i count) job (i + count) := by
  induction count generalizing i current with
  | zero => exact ⟨copied,unread⟩
  | succ count ih =>
    have ⟨before,after⟩ := one initial current job i copied unread
    simpa only [collect, Nat.add_assoc, Nat.add_comm 1 count] using ih _ _ before after

/-- Ticket `i` contains exactly the payload of weighted record `i`. The
first eight bytes of each weighted record are its `u64` sort key. -/
theorem collect_bytes (initial : Memory α) (job count : Nat) :
    Copied initial (collect job initial 0 count) job count := by
  simpa using (finish initial initial job 0 count (by simp [Copied]) (by simp [Unread])).1

/-- Decode the moved payload with the same record view as the weighted input.
No comparison between logical job values or serialized padding is needed. -/
theorem collect_records (initial : Memory α) (job count : Nat) (decode : (Fin job → α) → β)
    (expected : Fin count → β)
    (source : ∀ i : Fin count, decode (fun b => initial (i.val * (job+8) + 8 + b.val)) = expected i) :
    ∀ i : Fin count, decode (fun b => collect job initial 0 count (i.val * job + b.val)) = expected i := by
  intro i
  have bytes : (fun b : Fin job => collect job initial 0 count (i.val * job + b.val)) =
      (fun b : Fin job => initial (i.val * (job + 8) + 8 + b.val)) := by
    funext b
    exact collect_bytes initial job count i.val b.val i.isLt b.isLt
  rw [bytes]
  exact source i

theorem iteration_ranges (job i count cap : Nat) (live : i < count) (fits : count ≤ cap) :
    (i * (job + 8) + 8) + job ≤ cap * (job + 8) ∧
    i * job + job ≤ (i + 1) * (job + 8) ∧ (i + 1) * (job + 8) ≤ count * (job + 8) := by
  have step := Nat.mul_le_mul_right (job + 8) (show i+1 ≤ count by omega)
  have capBytes := Nat.mul_le_mul_right (job + 8) fits
  have readEnd : i * (job + 8) + 8 + job = (i + 1) * (job + 8) := by rw [Nat.add_mul]; omega
  refine ⟨readEnd ▸ Nat.le_trans step capBytes, ?_, step⟩
  rw [Nat.add_mul, Nat.mul_add i]
  omega

/-- The reused allocation and the optional successful shrink hold every
written record, and the final destination pointer difference yields the count. -/
theorem allocation_and_len (job count cap : Nat) (positive : 0 < job) (fits : count ≤ cap) :
    let oldBytes := cap * (job + 8)
    let newCap := oldBytes / job
    count * job ≤ newCap * job ∧ newCap * job ≤ oldBytes ∧ (count * job) / job = count := by
  dsimp only
  have enough : count * job ≤ cap * (job + 8) := by
    exact Nat.le_trans (Nat.mul_le_mul_right _ fits) (Nat.mul_le_mul_left _ (by omega))
  have lower := (Nat.le_div_iff_mul_le positive).mpr enough
  exact ⟨Nat.mul_le_mul_right _ lower, Nat.div_mul_le_self .., Nat.mul_div_cancel _ positive⟩

/-- Unsigned multiply-high followed by the linked four-bit shift. -/
theorem packedCapacity (cap : Nat) (bound : cap*32 < 2^63) :
    ((cap*32*12297829382473034411)/2^64)/16 = cap*32/24 := by
  omega
/-- The linked cursor subtraction, shift and multiply recover the ticket count. -/
theorem packedLength (n : Nat) (bound : n*24 < 2^63) :
    ((n*24/8)*12297829382473034411) % 2^64 = n := by
  have stride : n * 24 / 8 = 3*n := by omega
  rw [stride]
  have ident : (3*n)*12297829382473034411=n+2^64*(2*n) := by omega
  rw [ident, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  omega

/-- A scalar or unrolled `OnceLock::new` store stays inside its own row and
before every later row, provided the compiler's group fits in the slot array. -/
theorem publication_group_ranges (count start lanes stride offset width : Nat)
    (field : offset + width ≤ stride) (group : start + lanes ≤ count) :
    ∀ lane, lane < lanes →
      (start + lane) * stride + offset + width ≤ count * stride ∧
      ∀ later, lane < later →
        (start + lane) * stride + offset + width ≤ (start + later) * stride + offset := by
  intro lane live
  have localEnd : (start + lane) * stride + offset + width ≤ (start + lane + 1) * stride := by
    rw [Nat.add_mul (start + lane) 1 stride, Nat.one_mul]
    omega
  refine ⟨Nat.le_trans localEnd (Nat.mul_le_mul_right stride (by omega)), ?_⟩
  intro later ordered
  have next : start + lane + 1 ≤ start + later := by omega
  exact Nat.le_trans (Nat.le_trans localEnd (Nat.mul_le_mul_right stride next)) (Nat.le_add_right ..)

/-- Rust can test active layers before multiplying by the positive layer
height, or test the number of FORS trees before multiplying by its stride. -/
theorem xmss_nonempty (depth hits height : Nat) (live : 0 < height) :
    0 < (depth - hits) * height ↔ hits < depth := by
  rw [Nat.mul_pos_iff_of_pos_right live]
  omega

theorem fors_empty (trees height : Nat) : (height + 1) * trees = 0 ↔ trees = 0 := by
  simp [Nat.mul_eq_zero]

/-- A full group at each multiple of `lanes` below the rounded prefix,
followed by the scalar remainder, covers just the allocated rows. -/
theorem publication_rows (count lanes row : Nat) (live : 0 < lanes) :
    row < count ↔
      (∃ group lane, group < count / lanes ∧ lane < lanes ∧ row = group * lanes + lane) ∨
      ((count / lanes) * lanes ≤ row ∧ row < count) := by
  have rounded : count / lanes * lanes ≤ count := Nat.div_mul_le_self ..
  constructor
  · intro below
    by_cases bulk : row < count / lanes * lanes
    · left
      have g := (Nat.div_lt_iff_lt_mul live).mpr bulk
      exact ⟨row / lanes, row % lanes,g,Nat.mod_lt _ live,by
        have e := Nat.div_add_mod row lanes
        rw [Nat.mul_comm] at e
        exact e.symm⟩
    · exact Or.inr ⟨by omega,below⟩
  · rintro (⟨group,lane,g,l,rfl⟩ | ⟨_, below⟩)
    · have step := Nat.mul_le_mul_right lanes (show group + 1 ≤ count / lanes by omega)
      rw [Nat.add_mul, Nat.one_mul] at step
      omega
    · exact below

end ParallelCached.JobCollect
