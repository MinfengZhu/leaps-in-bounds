module
public import LeapsInBounds.Proofs.ThreeColorSixFinish
import LeapsInBounds.Proofs.ThreeColorSixChecks

namespace LeapsInBounds.Proofs.ThreeColorRamseyRecurrence

/-- Every three-coloring of the edges of K₃₁ contains a red triangle,
a blue triangle or a green four-clique. -/
public theorem upper31 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 4 31 :=
  ThreeColorFlag.Six.upper ThreeColorFlag.Six.allChecked

end LeapsInBounds.Proofs.ThreeColorRamseyRecurrence
