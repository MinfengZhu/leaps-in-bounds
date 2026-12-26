module
public import LeapsInBounds.Proofs.ThreeColorFull14Sat
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.FullCover
open Full14Sat
set_option maxHeartbeats 0 in
public theorem matrixFacts (k : Nat) (hk : k < 527) :
    (∀ i : Fin 14, template k i.val i.val = 3) ∧
    ∀ i j : Fin 14, i ≠ j → template k i.val j.val < 3 ∧
      template k i.val j.val = template k j.val i.val := by
  have all : ∀ k : Fin 527, (∀ i : Fin 14, template k.val i.val i.val = 3) ∧
      ∀ i j : Fin 14, i ≠ j → template k.val i.val j.val < 3 ∧
        template k.val i.val j.val = template k.val j.val i.val := by decide +kernel
  exact all ⟨k,hk⟩

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.FullCover
