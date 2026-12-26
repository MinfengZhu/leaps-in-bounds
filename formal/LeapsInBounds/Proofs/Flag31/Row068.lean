module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok06868 : block 0 6 8 6 8 = true := by decide +kernel
public theorem ok06877 : block 0 6 8 7 7 = true := by decide +kernel
public theorem ok06878 : block 0 6 8 7 8 = true := by decide +kernel
public theorem ok06886 : block 0 6 8 8 6 = true := by decide +kernel
public theorem ok06887 : block 0 6 8 8 7 = true := by decide +kernel
public theorem ok06888 : block 0 6 8 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
