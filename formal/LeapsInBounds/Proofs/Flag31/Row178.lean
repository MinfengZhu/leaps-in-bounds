module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok17868 : block 1 7 8 6 8 = true := by decide +kernel
public theorem ok17877 : block 1 7 8 7 7 = true := by decide +kernel
public theorem ok17878 : block 1 7 8 7 8 = true := by decide +kernel
public theorem ok17886 : block 1 7 8 8 6 = true := by decide +kernel
public theorem ok17887 : block 1 7 8 8 7 = true := by decide +kernel
public theorem ok17888 : block 1 7 8 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
