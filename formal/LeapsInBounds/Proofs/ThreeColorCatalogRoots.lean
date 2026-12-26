module
public import LeapsInBounds.Proofs.ThreeColorCatalog14
import all LeapsInBounds.Proofs.ThreeColorCatalog14
import all LeapsInBounds.Proofs.ThreeColorCatalog14Check

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open SmallLinks

public theorem classify14 {F : Fin 14 → Fin 14 → Fin 3}
    (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    (∃ x d m p, Star30 F x d m p ∧ PathArms d m ∧ ∀ i, 4 ≤ d i) ∨ Exceptional14 F :=
  classify14With Catalog14Sat.impossible sy nt

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
