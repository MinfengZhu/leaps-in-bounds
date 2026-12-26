module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok07768 : block 0 7 7 6 8 = true := by decide +kernel
public theorem ok07777 : block 0 7 7 7 7 = true := by decide +kernel
public theorem ok07778 : block 0 7 7 7 8 = true := by decide +kernel
public theorem ok07786 : block 0 7 7 8 6 = true := by decide +kernel
public theorem ok07787 : block 0 7 7 8 7 = true := by decide +kernel
public theorem ok07788 : block 0 7 7 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
