module
public import LeapsInBounds.Proofs.ThreeColor31Masks
public import LeapsInBounds.Proofs.ThreeColorFull14Sat
public import LeapsInBounds.Proofs.ThreeColorCatalog14Sat
public import LeapsInBounds.Proofs.ThreeColorLargeSat
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
set_option maxHeartbeats 0
set_option maxRecDepth 4096

@[expose] public def matrix (n k : ℕ) : ℕ → ℕ → ℕ :=
  if n = 14 then
    if k < 527 then Full14Sat.template k else Catalog14Sat.template
  else LargeSat.template n k

@[expose] public def label (n p i : ℕ) := ((p >>> (4*i)) % 16) % n

public abbrev Checked (n k : ℕ) (L : List (ℕ × ℕ)) :=
  ∀ c : Fin 3,
  let a := L.getD c.val (0,0)
  let w := (masks31 n).getD a.1 0
  a.1 < (masks31 n).length ∧
    ∀ i j : Fin n, i ≠ j →
      let u := label n a.2 i.val
      let v := label n a.2 j.val
      u ≠ v ∧ (matrix n k u v % 3 = c.val ↔ w.testBit (16*i.val+j.val) = true)

end LeapsInBounds.Proofs.ThreeColorFlag.Links
