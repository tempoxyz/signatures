import Release.Subtrees
import Release.Table

open Spec.Fips205
namespace SlhParallel.Plan
set_option maxHeartbeats 1000000

structure Site where
  layer : Nat
  tree : Nat
  leaf : Nat

def Site.top (s : Site) := {Adrs.zero with layer := s.layer, tree := s.tree}
def Site.addr (s : Site) := wotsLeafAdrs s.top s.leaf

structure Layer where
  site : Site
  lower : List Bytes
  upper : List (List Bytes)
  table : Table.Rows
  key : Bytes

/-- Each layer can be scheduled before the FORS result and all preceding
    layer messages are known. -/
def prepare (sk pk : Bytes) (s : Site) : Layer :=
  let rows := Table.generate sk pk s.addr
  ⟨s, Subtrees.low sk pk s.top s.leaf, Subtrees.high sk pk s.top s.leaf,
     rows, Table.compress rows pk s.addr⟩

def consume (pk : Bytes) (acc : Bytes × Bytes) (l : Layer) : Bytes × Bytes :=
  let s := l.site
  let auth := Subtrees.assemble pk s.top s.leaf l.lower l.upper
  let sig := Table.select l.table acc.2 ++ auth
  let root := climb shake_128s l.key s.leaf s.leaf auth 9 pk (s.top.setTypeAndClear TREE)
  (acc.1 ++ sig, root)

theorem auth_size (sk pk : Bytes) (s : Site) :
    (xmssAuth shake_128s sk s.leaf pk s.top).length = shake_128s.hp * shake_128s.n := by
  have aux (js : List Nat) :
      (js.flatMap fun j => xmssNode shake_128s sk (sibling (s.leaf / 2 ^ j)) j pk s.top).length =
        js.length * shake_128s.n := by
    induction js with
    | nil => simp
    | cons j js ih =>
      have hn : (xmssNode shake_128s sk (sibling (s.leaf / 2 ^ j)) j pk s.top).length =
          shake_128s.n := by
        cases j <;> rw [xmssNode] <;> exact Spec.Keccak.shake256_length _ _
      rw [List.flatMap_cons, List.length_append, hn, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
  rw [xmssAuth, aux, List.length_range]

/-- The precomputed public key replaces WOTS recovery without changing
    the message passed to the next layer. -/
theorem consume_eq (sk pk : Bytes) (s : Site) (out m : Bytes) :
    consume pk (out,m) (prepare sk pk s) =
      let sig := xmssSign shake_128s m sk s.leaf pk s.top
      (out ++ sig, xmssPkFromSig shake_128s s.leaf sig m pk s.top) := by
  dsimp only [consume, prepare, xmssPkFromSig, xmssSign]
  erw [Subtrees.assemble_eq, ← Table.select_eq sk pk s.addr m,
    List.take_left' (Table.select_size sk pk s.addr m),
    List.drop_left' (Table.select_size sk pk s.addr m),
    List.take_of_length_le (Nat.le_of_eq (auth_size sk pk s))]
  change (_, _) = (_, climb _ (wotsPkFromSig _ _ _ _ s.addr) _ _ _ _ _ _)
  rw [Table.recover]
  rfl

def coords : Nat → Nat → Nat → Nat → List Site
  | 0, _, _, _ => []
  | n+1, j, tree, leaf =>
    ⟨j,tree,leaf⟩ :: coords n (j+1) (tree >>> 9) (tree % 512)

def project (st : Bytes × Bytes × Nat × Nat) := (st.1, st.2.1)

theorem layers_eq (sk pk : Bytes) (n j t i : Nat) (out m : Bytes) :
    ((coords n j t i).map (prepare sk pk)).foldl (consume pk) (out,m) =
      project (((List.range n).map (fun k => j + k)).foldl (htStep shake_128s sk pk)
        (out,m,t,i)) := by
  induction n generalizing j out m t i with
  | zero => rfl
  | succ n ih =>
    rw [coords, List.map_cons, List.foldl_cons, consume_eq,
      show n+1 = 1+n by omega, List.range_add, List.map_append, List.map_map,
      List.foldl_append]
    have he : (fun k => j + k) ∘ (fun k => 1+k) = (fun k => (j+1)+k) := by
      funext k
      simp [Nat.add_assoc]
    rw [he]
    exact ih (j+1) (t >>> 9) (t % 512) _ _

def signHt (sk pk : Bytes) (t i : Nat) (m : Bytes) :=
  (((coords 7 0 t i).map (prepare sk pk)).foldl (consume pk) ([],m)).1

theorem signHt_eq (sk pk : Bytes) (t i : Nat) (m : Bytes) :
    signHt sk pk t i m = htSign shake_128s m sk pk t i := by
  rw [signHt, layers_eq]
  simp only [Nat.zero_add]
  rfl

end SlhParallel.Plan
