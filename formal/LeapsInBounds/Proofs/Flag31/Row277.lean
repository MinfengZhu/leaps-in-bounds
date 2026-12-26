module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok27768 : block 2 7 7 6 8 = true := by decide +kernel
public theorem ok27777 : block 2 7 7 7 7 = true := by decide +kernel
public theorem ok27778 : block 2 7 7 7 8 = true := by decide +kernel
public theorem ok27786 : block 2 7 7 8 6 = true := by decide +kernel
public theorem ok27787 : block 2 7 7 8 7 = true := by decide +kernel
public theorem ok27788 : block 2 7 7 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
