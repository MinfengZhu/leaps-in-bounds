module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok18768 : block 1 8 7 6 8 = true := by decide +kernel
public theorem ok18777 : block 1 8 7 7 7 = true := by decide +kernel
public theorem ok18778 : block 1 8 7 7 8 = true := by decide +kernel
public theorem ok18786 : block 1 8 7 8 6 = true := by decide +kernel
public theorem ok18787 : block 1 8 7 8 7 = true := by decide +kernel
public theorem ok18788 : block 1 8 7 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
