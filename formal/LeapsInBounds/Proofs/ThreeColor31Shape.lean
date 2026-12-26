module
public import LeapsInBounds.Proofs.ThreeColorFlag31
import all LeapsInBounds.Proofs.ThreeColorFlag31
/-!
## Remaining finite inequalities

For a green five-vertex graph, the base-six digits of its code count
vertices of each degree. The two unpriced cases carry weight zero.
-/

open Finset
namespace LeapsInBounds.Proofs.ThreeColorFlag


@[expose] public def greenWeight : ℕ → ℤ
  | 5 => 55986999816275696
  | 15 => 30709388805823604
  | 25 => -40581605790669752
  | 50 => 58902341588755056
  | 60 => -82925358799836064
  | 85 => 59262830774501760
  | 120 => -1874413348419772
  | 145 => 144456279541763136
  | 180 => 52206760189548304
  | 235 => 18659802231134272
  | 330 => 34905080130362704
  | 540 => 44553900295267664
  | _ => 0

public def greenShape (C : Coloring) (U : Finset V) : ℤ :=
  greenWeight (∑ x ∈ U, 6 ^ #(U.filter fun y => x ≠ y ∧ edgeColor C x y = 2))

/-- The green neighborhood test only needs the induced coloring. -/
public def LinkEstimate : Prop :=
  ∀ (C : Coloring) (N : Finset V), 14 ≤ #N → #N ≤ 16 →
    (∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x ≠ y → x ≠ z → y ≠ z →
      edgeColor C x y = edgeColor C x z → edgeColor C x y ≠ edgeColor C y z) →
    (∑ U ∈ N.powersetCard 5, greenShape C U) ≤ linkCap #N

end LeapsInBounds.Proofs.ThreeColorFlag
