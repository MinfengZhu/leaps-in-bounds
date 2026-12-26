module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok28868 : block 2 8 8 6 8 = true := by decide +kernel
public theorem ok28877 : block 2 8 8 7 7 = true := by decide +kernel
public theorem ok28878 : block 2 8 8 7 8 = true := by decide +kernel
public theorem ok28886 : block 2 8 8 8 6 = true := by decide +kernel
public theorem ok28887 : block 2 8 8 8 7 = true := by decide +kernel
public theorem ok28888 : block 2 8 8 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
