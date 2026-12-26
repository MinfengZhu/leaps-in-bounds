module
public import LeapsInBounds.Proofs.ThreeColorCatalogCommon
namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
public def FixedCopy (M : ℕ → ℕ → ℕ) (F : Fin 14 → Fin 14 → Fin 3) : Prop :=
  ∃ e : Fin 14 ↪ Fin 14, ∀ i j, i ≠ j → F (e i) (e j) = codedColor M i j

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
