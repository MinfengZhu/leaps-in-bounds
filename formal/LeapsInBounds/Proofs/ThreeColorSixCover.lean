module
public import LeapsInBounds.Proofs.ThreeColorSixTrace0
public import LeapsInBounds.Proofs.ThreeColorSixTrace1
public import LeapsInBounds.Proofs.ThreeColorSixTrace2
public import LeapsInBounds.Proofs.ThreeColorSixTrace3
public import LeapsInBounds.Proofs.ThreeColorSixTrace4
public import LeapsInBounds.Proofs.ThreeColorSixTrace5
namespace LeapsInBounds.Proofs.ThreeColorFlag.Six
public theorem covered : Good [] :=
  (merge (merge (merge p0 (merge (merge p1 (merge p2 p3 (merge p4 (merge p5 p6 p7) p8)) (merge p9 p10 (merge p11 (merge p12 p13 p14) p15))) (merge p16 p17 p18) p19) (merge p20 (merge p21 (merge p22 p23 p24) p25) p26)) (merge p27 p28 p29) p30) p31 p32)
end LeapsInBounds.Proofs.ThreeColorFlag.Six
