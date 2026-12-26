module
import LeapsInBounds.Proofs.ThreeColor31Decode
public import LeapsInBounds.Proofs.ThreeColor31MapBase
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
set_option maxHeartbeats 0
set_option maxRecDepth 4096
public theorem maps0 (i : Fin 22) : ∃ L, Checked 14 (0+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "0V=K`2]`S4>PE0gh]J>D82X9E9PVg3]2`|I3FX5NT`2X9E9PVg3]:PE0gh]J>D81|2h6_EcQ21`|I3FX5NT`2X9E9PVg3]B0=Y:1dlNXE0V=K`2]`S4>PE0gh]J>D83P@X9]ZIMaK0DfQ9gB<dZ4PDgV;K89`K0DfQ9gB<dZ3P@X9]ZIMaS0TjfLI391N5096Z|lDLif`aA_BBHY`H2DfjM>ZT8AX08a@UUWR;g2DfjM>ZT8A``aA_BBHY`H6>>jEB2;56[08a@UUWR;g2DfjM>ZT8A@PbF_cAU4925096Z|lDLif`aA_BBHY`H7X2c0<M_V711gjRY<fA5416a::PCG^C41gjRY<fA547X2c0<M_V79`8FA1LjbMR9Ph|R69A^G=aF:6CB2dWa:JF]K;J2<58aF:6CB2dWa9Ph|R69A^GEAcZMKACPY0;P@ZaXCCLi>@TJ_ca5@X9<JL5R]JD8^L14B=6MJR;g<JL5R]JD8^<@TJ_ca5@X91RDkM>^02=I14B=6MJR;g<JL5R]JD8^<@TJ_ca5@X9<JL5R]JD8^L14B=6MJR;g<JL5R]JD8^L14B=6MJR;g1RDkM>^02=QAS[@|ES2aU1RDkM>^02=I14B=6MJR;g=P@6:gj<5if1d|^3Vf5BA?TV3b^Bg47X14b@iFWY8g?TV3b^Bg47`1d|^3Vf5BA"
  have h : ∀ j : Fin 22, Checked 14 (0+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps1 (i : Fin 22) : ∃ L, Checked 14 (22+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% ">PVeM`d^@:Z14b@iFWY8g?TV3b^Bg47hQdL@fEjVh0=P@6:gj<5if1d|^3Vf5BA@P@ZaX3c]E>bfAB:GSLPQ9FTkD<mV:0224B=6MH^]b9FTkD<mV:0:bfAB:GSLPQAf>BBiJT3<424B=6MH^]b9FTkD<mV:0:bfAB:GSLPQ9FTkD<mV:0224B=6MH^]b9FTkD<mV:0224B=6MH^]bAf>BBiJT3<<aRLWRYgD1@Af>BBiJT3<424B=6MH^]b5096Z|D?LiVad1_fE889YBJU99G<Pi:[08a@UUjQ;gBJU99G<Pi:Sad1_fE889Y<V>he^2199]08a@UUjQ;gBJU99G<Pi:CB[<9iR1<GI5096Z|D?LiVad1_fE889YCP@6Z>dBMKf0fib2EW>@H<R=Kf6m0Q:L24b@eQFZKc<R=Kf6m0Q:d0fib2EW>@H6`>GFXjd12K24b@eQFZKc<R=Kf6m0Q:d0fib2EW>@H<R=Kf6m0Q:L24b@eQFZKc<R=Kf6m0Q:L24b@eQFZKc6`>GFXjd12SA|IcfX78DQ6`>GFXjd12K24b@eQFZKc=PH4bZ;ELiVbdG6L]T2RQE@S5XSIY:?]14S@FMYR;gE@S5XSIY:?UbdG6L]T2RQDVnbP[UD@<|14S@FMYR;gE@S5XSIY:?]2J|0M<;EiY=PH4bZ;ELiVbdG6L]T2RQ"
  have h : ∀ j : Fin 22, Checked 14 (22+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps2 (i : Fin 22) : ∃ L, Checked 14 (44+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "10BV`Z;KDGfB3ZT5B;7cI@H<bedi42Z>0@b4FMISjb@H<bedi42ZfB3ZT5B;7cIFJ@U|@JiH>;0@b4FMISjb@H<bedi42ZfB3ZT5B;7cI@H<bedi42Z>0@b4FMISjb@H<bedi42Z>0@b4FMISjbFJ@U|@JiH>32SA^V>W@@eFJ@U|@JiH>;0@b4FMISjbGPH`D8]|Ki>AdUUhY;3d826FjU2@;3cC``B_D0JIHN9R^|4?MIP6i243V2YUM;g9R^|4?MIP6i243V2YUM;g26FjU2@;3c;AdUUhY;3d826FjU2@;3ck243V2YUM;gHP@6Z|3C]G>3V:gkI55b0JjEI8Ti|RB434b@UMHZmbJjEI8Ti|RB<3V:gkI55b0I`DiN?[X@6034b@UMHZmbJjEI8Ti|RB<3V:gkI55b0JjEI8Ti|RB434b@UMHZmbJjEI8Ti|RB434b@UMHZmbI`DiN?[X@6@C_:3Q<WEDRI`DiN?[X@6034b@UMHZmb30DY@Vcj=i:3V:_]M55b0KP@6k:JKUCL0P:5bLF_9GKP@6k:JKUC<3V:_]M55b0I`Di]][X@6H0P:5bLF_9GKP@6k:JKUCL34bHGAK[LR30DY@Vcj=i:3V:_]M55b0LV04Z>3CMK^SV;BFML7b0NP@6^;j|LETc4P@eIHZKcNP@6^;j|LE|SV;BFML7b0"
  have h : ∀ j : Fin 22, Checked 14 (44+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps3 (i : Fin 22) : ∃ L, Checked 14 (66+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "MdLAbZSk@6Pc4P@eIHZKcNP@6^;j|LE|SV;BFML7b0NP@6^;j|LETc4P@eIHZKcNP@6^;j|LETc4P@eIHZKcMdLAbZSk@6`34b`MAWU[RMdLAbZSk@6Pc4P@eIHZKcOTQ|[20E>g6T|3UJQ@`mIQh6cm<=PA:jS<TME0XbifQh6cm<=PA:2T|3UJQ@`mIPTMXD;42^?kS<TME0XbifQh6cm<=PA:2T|3UJQ@`mIQh6cm<=PA:jS<TME0XbifQh6cm<=PA:jS<TME0XbifPTMXD;42^?;4gH^WY1<BAPTMXD;42^?kS<TME0XbifD2X4J<<?MKVR6||DMI33J>d1<NKD^PbRB0U@SQiYKc>d1<NKD^PbRR6||DMI33JDdPUUZ;KH@SB0U@SQiYKc>d1<NKD^PbRR6||DMI33J>d1<NKD^PbRB0U@SQiYKc>d1<NKD^PbRB0U@SQiYKcDdPUUZ;KH@cQ>PaKSb5DFDdPUUZ;KH@SB0U@SQiYKcOTJ|S20gFCF44B]T>HJ=OShn<<G5X:6A44B]T>HJ=OOTJ|S20gFCN4gWQiZ0Ea8RP@ZUd1C[iK4gWQiZ0Ea8OTJ|S20gFCN4gWQiZ0Ea8RP@ZUd1C[ikSDSMD0hfJbOTJ|S20gFCF44BYd>9J=OShf><G5X:6A44BYd>9J=OOTJ|S20gFCN4gfQiZ0Ea8"
  have h : ∀ j : Fin 22, Checked 14 (66+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩

end LeapsInBounds.Proofs.ThreeColorFlag.Links
