module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok08668 : block 0 8 6 6 8 = true := by decide +kernel
public theorem ok08677 : block 0 8 6 7 7 = true := by decide +kernel
public theorem ok08678 : block 0 8 6 7 8 = true := by decide +kernel
public theorem ok08686 : block 0 8 6 8 6 = true := by decide +kernel
public theorem ok08687 : block 0 8 6 8 7 = true := by decide +kernel
public theorem ok08688 : block 0 8 6 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
