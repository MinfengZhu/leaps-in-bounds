module
public import LeapsInBounds.Proofs.ThreeColorSixData
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six
set_option maxHeartbeats 0
set_option maxRecDepth 4096
private theorem test0 : ([417689270395664210580, 713125405951168748180, 491480820663168932500, 491480819837478509220] : List ℕ).all ok = true := by decide +kernel
public theorem check95 : block95.all ok = true := by
  change ([417689270395664210580, 713125405951168748180, 491480820663168932500, 491480819837478509220]).all ok = true
  simp only [List.all_append,test0,Bool.and_self]

end LeapsInBounds.Proofs.ThreeColorFlag.Six
