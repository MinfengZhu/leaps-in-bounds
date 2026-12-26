module
import LeapsInBounds.Proofs.ThreeColor31Decode
public import LeapsInBounds.Proofs.ThreeColor31MapBase
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
set_option maxHeartbeats 0
set_option maxRecDepth 4096
public theorem maps8 (i : Fin 22) : ∃ L, Checked 14 (176+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "SFE6k`4j:8N4gD196b]SYPPH8C^RAMkl04D9cQYY;g76YI8<M_4YjeVXBLGb0QM7PP:I><=MineVXBLGb0QM76YI8<M_4YjeVXBLGb0QM7PP:I><=Min`8=3QYkU8E=PA22;CcKi^Q`m@iEjJH0`J8hA8Ke[`|1<B@hZiEFc>jA:RCd^0FeA3QM|^D=BR>jA:RCd^0F]1<B@hZiEFc>J8|SeUZAB<A>GD2Q6`[f10M@bTJkSc8FckYA>BQ6110M@bTJkSc8A>GD2Q6`[faJN?=bA:d8@F0S@eIHZ=_b^b8Mi6C86i5_J3C85M6Vb^b8Mi6C86AF0S@eIHZ=__hEKH2YXc`|C0S@eIHZ=_M|j8Mi6C96@3[K3a85M6VM2H4Z>3C]iE3[K3a85M6VM|j8Mi6C96XSE7Y;gH:a0M2H4Z>3C]iE3[K3a85M6VM|j8Mi6C96@3[K3a85M6VM2H4Z>3C]iE3[K3a85M6VM2H4Z>3C]i]SE7Y;gH:a0JHMK86YXc`|SE7Y;gH:a0M2H4Z>3C]iU3<Q@GIYRKcT@kBR[F3H7I6g1|j8DQiILP94j:;ELKN6g1|j8DQiIT@kBR[F3H7Q4JGBLeJ0k8LP94j:;ELKN6g1|j8DQiIT@kBR[F3H7I6g1|j8DQiILP94j:;ELKN6g1|j8DQiILP94j:;ELKV4JGBLeJ0k8"
  have h : ∀ j : Fin 22, Checked 14 (176+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps9 (i : Fin 22) : ∃ L, Checked 14 (198+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "ch>PE7Q:<?S4JGBLeJ0k8LP94j:;ELKV3<Q@GIYRKc|<njL@9P]DBc6:@LeFNX<LP94j:;ELKFc6:@LeFNX<|<njL@9P]DRUaGW3:1|UBLP94j:;ELKFc6:@LeFNX<|<njL@9P]DBc6:@LeFNX<LP94j:;ELKFc6:@LeFNX<LP94j:;ELKVUaGW3:1|UBJf@1R[fb3UQUaGW3:1|UBLP94j:;ELKV3<Q@GIYRKcH|mDFj9a0XR6E=70VbHgZLP94j:;ELKV6E=70VbHgZH|mDFj9a0X2S]WbB?960ELP94j:;ELKV6E=70VbHgZH|mDFj9a0XR6E=70VbHgZLP94j:;ELKV6E=70VbHgZLP94j:;ELK6S]WbB?960EdXZi0`D6kF5S]WbB?960ELP94j:;ELKV3<Q@FMYR;gch^XA|Ke0BD3_]2IPU@cILP94bZ;ELiF3_]2IPU@cIch^XA|Ke0BL6g5=RM[6@RLP94bZ;ELiF3_]2IPU@cIch^XA|Ke0BD3_]2IPU@cILP94bZ;ELiF3_]2IPU@cILP94bZ;ELiN6g5=RM[6@RJh]E83|4J>K6g5=RM[6@RLP94bZ;ELiN088YaF]Ucach^XA|Ke0BT64H^j8WE4g3019=fZ]L>V64H^j8WE4gch^XA|Ke0BL6g5=RM[6@R3019=fZ]L>V64H^j8WE4g"
  have h : ∀ j : Fin 22, Checked 14 (198+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps10 (i : Fin 22) : ∃ L, Checked 14 (220+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "dP0cE7i|RhN088YaF]Ucach^XA|Ke0BT3<Q@FMYR;gM4Z6Uke^4QP6V@d<EW9S^LP94bZ;ELiV6V@d<EW9S^M4Z6Uke^4QXS@eXL_fU84LP94bZ;ELiV6V@d<EW9S^M4Z6Uke^4QP6V@d<EW9S^LP94bZ;ELiV6V@d<EW9S^LP94bZ;ELi^S@eXL_fU84d`4RVYj<Id]S@eXL_fU84LP94bZ;ELiVc0B@J]iQFcIFE`9kS]X0b3eL5P9c]:VL6@2B[=?dJf3eL5P9c]:VIFE`9kS]X0:cZ2>IO|55@L6@2B[=?dJf3eL5P9c]:VIFE`9kS]X0b3eL5P9c]:VL6@2B[=?dJf3eL5P9c]:VL6@2B[=?dJ>cZ2>IO|55@NXV[0<I^Ea<cZ2>IO|55@L6@2B[=?dJ^F83TfF8Y7gATY3NAbd;;80LYfUa193^e2IPdf29mh>0LYfUa193^ATY3NAbd;;8R<M`;BVNI1e2IPdf29mh>0LYfUa193^1P;e^<>8I`]F83TfF8Y7gATY3NAbd;;P3<Q@GIYRKccd5cV;BV0|CC`@;fL5BY^LP94j:;ELKFC`@;fL5BY^cd5cV;BV0|KV^HfLAb4PMLP94j:;ELKFC`@;fL5BY^cd5cV;BV0|CC`@;fL5BY^LP94j:;ELKFC`@;fL5BY^LP94j:;ELKNV^HfLAb4PM"
  have h : ∀ j : Fin 22, Checked 14 (220+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps11 (i : Fin 22) : ∃ L, Checked 14 (242+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "J26JaV[@:eMV^HfLAb4PMLP94j:;ELKV3<Q@FMYR;g||l`Z9FV@QMV<1d|^WE4VLP94bZ;ELiNV<1d|^WE4V||l`Z9FV@QUUU7F=ab4:|LP94bZ;ELiNV<1d|^WE4V||l`Z9FV@QMV<1d|^WE4VLP94bZ;ELiNV<1d|^WE4VLP94bZ;ELiVUU7F=ab4:|cT9PVem|R`TUU7F=ab4:|LP94bZ;ELiV34S@WE[VHcHPHTECTk[<25gDI7ZK2C8LPH4j|Je4K65gDI7ZK2C8HPHTECTk[<234S|JRLOUALPH4j|Je4K65gDI7ZK2C8HPHTECTk[<25gDI7ZK2C8LPH4j|Je4K65gDI7ZK2C8LPH4j|Je4K634S|JRLOUAXhV:k@MCH2134S|JRLOUALPH4j|Je4KV3<Q@GIYRKcTjEIQV2Q8?CCLPQMb[X3ELP94j:;ELKFCLPQMb[X3ETjEIQV2Q8?SD_:;dD84iILP94j:;ELKFCLPQMb[X3ETjEIQV2Q8?CCLPQMb[X3ELP94j:;ELKFCLPQMb[X3ELP94j:;ELKVD_:;dD84iIJR3<|CN5MXRD_:;dD84iILP94j:;ELKV3<Q@GIYRKccTYI<YBgcPHVML7`ZbT8ELP94j:;ELKNVML7`ZbT8EcTYI<YBgcPHV<=S9EjN64LP94j:;ELKNVML7`ZbT8E"
  have h : ∀ j : Fin 22, Checked 14 (242+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩

end LeapsInBounds.Proofs.ThreeColorFlag.Links
