module
public import LeapsInBounds.Proofs.ThreeColorSixCheck0
public import LeapsInBounds.Proofs.ThreeColorSixCheck1
public import LeapsInBounds.Proofs.ThreeColorSixCheck2
public import LeapsInBounds.Proofs.ThreeColorSixCheck3
public import LeapsInBounds.Proofs.ThreeColorSixCheck4
public import LeapsInBounds.Proofs.ThreeColorSixCheck5
public import LeapsInBounds.Proofs.ThreeColorSixCheck6
public import LeapsInBounds.Proofs.ThreeColorSixCheck7
public import LeapsInBounds.Proofs.ThreeColorSixCheck8
public import LeapsInBounds.Proofs.ThreeColorSixCheck9
public import LeapsInBounds.Proofs.ThreeColorSixCheck10
public import LeapsInBounds.Proofs.ThreeColorSixCheck11
public import LeapsInBounds.Proofs.ThreeColorSixCheck12
public import LeapsInBounds.Proofs.ThreeColorSixCheck13
public import LeapsInBounds.Proofs.ThreeColorSixCheck14
public import LeapsInBounds.Proofs.ThreeColorSixCheck15
public import LeapsInBounds.Proofs.ThreeColorSixCheck16
public import LeapsInBounds.Proofs.ThreeColorSixCheck17
public import LeapsInBounds.Proofs.ThreeColorSixCheck18
public import LeapsInBounds.Proofs.ThreeColorSixCheck19
public import LeapsInBounds.Proofs.ThreeColorSixCheck20
public import LeapsInBounds.Proofs.ThreeColorSixCheck21
public import LeapsInBounds.Proofs.ThreeColorSixCheck22
public import LeapsInBounds.Proofs.ThreeColorSixCheck23
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six
set_option maxHeartbeats 0
set_option maxRecDepth 4096
public theorem allChecked : catalog.all ok = true := by
  unfold catalog
  simp only [List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,check11,check12,check13,check14,check15,check16,check17,check18,check19,check20,check21,check22,check23,check24,check25,check26,check27,check28,check29,check30,check31,check32,check33,check34,check35,check36,check37,check38,check39,check40,check41,check42,check43,check44,check45,check46,check47,check48,check49,check50,check51,check52,check53,check54,check55,check56,check57,check58,check59,check60,check61,check62,check63,check64,check65,check66,check67,check68,check69,check70,check71,check72,check73,check74,check75,check76,check77,check78,check79,check80,check81,check82,check83,check84,check85,check86,check87,check88,check89,check90,check91,check92,check93,check94,check95,Bool.and_self]

end LeapsInBounds.Proofs.ThreeColorFlag.Six
