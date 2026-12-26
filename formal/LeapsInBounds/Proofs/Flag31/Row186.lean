module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok18668 : block 1 8 6 6 8 = true := by decide +kernel
public theorem ok18677 : block 1 8 6 7 7 = true := by decide +kernel
public theorem ok18678 : block 1 8 6 7 8 = true := by decide +kernel
public theorem ok18686 : block 1 8 6 8 6 = true := by decide +kernel
public theorem ok18687 : block 1 8 6 8 7 = true := by decide +kernel
public theorem ok18688 : block 1 8 6 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
