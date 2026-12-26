module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok17768 : block 1 7 7 6 8 = true := by decide +kernel
public theorem ok17777 : block 1 7 7 7 7 = true := by decide +kernel
public theorem ok17778 : block 1 7 7 7 8 = true := by decide +kernel
public theorem ok17786 : block 1 7 7 8 6 = true := by decide +kernel
public theorem ok17787 : block 1 7 7 8 7 = true := by decide +kernel
public theorem ok17788 : block 1 7 7 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
