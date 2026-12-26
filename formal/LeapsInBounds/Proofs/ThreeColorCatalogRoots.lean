module
public import LeapsInBounds.Proofs.ThreeColorDenseRoots
public import LeapsInBounds.Proofs.ThreeColorCatalog13
public import LeapsInBounds.Proofs.ThreeColorCatalog14
import all LeapsInBounds.Proofs.ThreeColorCatalog13
import all LeapsInBounds.Proofs.ThreeColorCatalog14
import all LeapsInBounds.Proofs.ThreeColorCatalog14Check
import all LeapsInBounds.Proofs.ThreeColorCatalog13Check
import all LeapsInBounds.Proofs.ThreeColorRootPairs
import all LeapsInBounds.Proofs.ThreeColorCanonical30
import all LeapsInBounds.Proofs.ThreeColorGlue30
import all LeapsInBounds.Proofs.ThreeColorRoot30
import all LeapsInBounds.Proofs.ThreeColorSmallLinks

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
open SmallLinks ThreeColorRamsey

public theorem classify14 {F : Fin 14 → Fin 14 → Fin 3}
    (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    (∃ x d m p, Star30 F x d m p ∧ PathArms d m ∧ ∀ i, 4 ≤ d i) ∨ Exceptional14 F :=
  classify14With Catalog14Sat.impossible sy nt

public def BalancedCases (r t : ℕ) : Prop :=
  ∀ m : Fin 3 → ℕ, (∀ i, m i ∈ twoColorMasks 4) → StarCase 8 r t (fun _ => 4) m

public def ExceptionalCase (r t : ℕ) : Prop :=
  ∀ (σ : Fin 3 ↪ Fin 3) (F : Blocks30 (blockSizes 8 8 13) → Blocks30 (blockSizes 8 8 13) → Fin 3),
    (∀ a z, F a z = F z a) →
    (∀ x y : Fin 8, x ≠ y → F ⟨0,x⟩ ⟨0,y⟩ = if bit r x y then 1 else 2) →
    (∀ x y : Fin 8, x ≠ y → F ⟨1,x⟩ ⟨1,y⟩ = if bit t x y then 0 else 2) →
    (∀ x y : Fin 13, x ≠ y → F ⟨2,x⟩ ⟨2,y⟩ = σ (codedColor Catalog13Sat.template x y)) →
    BlockHit F

public theorem classify13 {F : Fin 13 → Fin 13 → Fin 3}
    (sy : ∀ i j, F i j = F j i) (nt : NoMonoTri30 F) :
    (∃ x d m p, Star30 F x d m p ∧ ∀ i, d i = 4) ∨ Exceptional13 F :=
  classifyWith Catalog13Sat.impossible sy nt

public theorem upperOfCatalog
    (h13 : ∀ r ∈ masks8, ∀ t ∈ masks8, r ≤ t → BalancedCases r t ∧ ExceptionalCase r t)
    (h14 : ∀ r ∈ masks8, ∀ t ∈ masks7, DoubleCases r t) :
    UpperBound 3 3 4 30 := by
  apply upperOfDensePairs _ h14
  intro r a t b le F sy hr ht
  obtain ⟨balanced,exceptional⟩ := h13 r a t b le
  by_contra bad
  have nt : NoMonoTri30 (fun i j => F (greenV 8 13 i) (greenV 8 13 j)) := greenNT sy bad
  rcases classify13 (fun _ _ => sy _ _) nt with ⟨x,d,m,p,s,q⟩|⟨e,σ,h⟩
  · have eq : d = fun _ => 4 := funext q
    subst d
    exact bad (starHit sy hr ht s (balanced m s.mask))
  let p (i : Fin 3) : Fin (blockSizes 8 8 13 i) ↪ Fin (blockSizes 8 8 13 i) :=
    if h : i = 2 then h.symm ▸ (show Fin (blockSizes 8 8 13 2) ↪ Fin (blockSizes 8 8 13 2) from e)
    else Function.Embedding.refl _
  let f : Blocks30 (blockSizes 8 8 13) ↪ Blocks30 (blockSizes 8 8 13) :=
    ⟨Sigma.map id (fun i => p i), Function.injective_id.sigma_map (fun i => (p i).injective)⟩
  have hit := exceptional σ (fun i j => F (f i) (f j)) (fun _ _ => sy _ _) hr ht h
  exact bad (hitMap id (fun _ => Iff.rfl) f (fun _ => rfl) (fun _ _ => rfl) hit)

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
