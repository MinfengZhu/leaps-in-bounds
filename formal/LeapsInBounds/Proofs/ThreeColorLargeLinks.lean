module
public import LeapsInBounds.Proofs.ThreeColorLarge
import all LeapsInBounds.Proofs.ThreeColorLarge
import all LeapsInBounds.Proofs.ThreeColorLargeCheck0
import all LeapsInBounds.Proofs.ThreeColorLargeCheck1
import all LeapsInBounds.Proofs.ThreeColorLargeCheck2
import all LeapsInBounds.Proofs.ThreeColorLargeCheck3
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorSmallLinks

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open LargeSat SmallLinks

public theorem classifyLarge {n : ℕ} (sz : n = 15 ∨ n = 16) {F : Fin n → Fin n → Fin 3}
    (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) : LargeLink F := by
  apply largeWith sz sy nt
  intro m hm
  rcases sz with rfl|rfl
  · change m ∈ masks4 at hm
    simp [masks4] at hm
    rcases hm with rfl|rfl|rfl
    · exact impossible0
    · exact impossible1
    · exact impossible2
  change m ∈ masks5 at hm
  simp [masks5] at hm
  subst m
  exact impossible3

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
