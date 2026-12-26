module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok16868 : block 1 6 8 6 8 = true := by decide +kernel
public theorem ok16877 : block 1 6 8 7 7 = true := by decide +kernel
public theorem ok16878 : block 1 6 8 7 8 = true := by decide +kernel
public theorem ok16886 : block 1 6 8 8 6 = true := by decide +kernel
public theorem ok16887 : block 1 6 8 8 7 = true := by decide +kernel
public theorem ok16888 : block 1 6 8 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
