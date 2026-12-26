module
public import LeapsInBounds.Proofs.ThreeColorFlagGrid
import all LeapsInBounds.Proofs.ThreeColorFlag31
namespace LeapsInBounds.Proofs.ThreeColorFlag
set_option maxHeartbeats 0
set_option maxRecDepth 20000

public theorem ok28668 : block 2 8 6 6 8 = true := by decide +kernel
public theorem ok28677 : block 2 8 6 7 7 = true := by decide +kernel
public theorem ok28678 : block 2 8 6 7 8 = true := by decide +kernel
public theorem ok28686 : block 2 8 6 8 6 = true := by decide +kernel
public theorem ok28687 : block 2 8 6 8 7 = true := by decide +kernel
public theorem ok28688 : block 2 8 6 8 8 = true := by decide +kernel

end LeapsInBounds.Proofs.ThreeColorFlag
