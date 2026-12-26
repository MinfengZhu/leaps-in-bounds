module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok26868 : block 2 6 8 6 8 = true := by decide +kernel
public theorem ok26877 : block 2 6 8 7 7 = true := by decide +kernel
public theorem ok26878 : block 2 6 8 7 8 = true := by decide +kernel
public theorem ok26886 : block 2 6 8 8 6 = true := by decide +kernel
public theorem ok26887 : block 2 6 8 8 7 = true := by decide +kernel
public theorem ok26888 : block 2 6 8 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
