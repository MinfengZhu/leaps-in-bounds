module
import LeapsInBounds.Proofs.ThreeColor31Decode
public import LeapsInBounds.Proofs.ThreeColor31MapBase
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
set_option maxHeartbeats 0
set_option maxRecDepth 4096
public theorem maps16 (i : Fin 22) : ∃ L, Checked 14 (352+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "||;AFk=0BV:34bDDN6ZlfI2@kUWRTl<TUM9bJ_1@bDI2@kUWRTl<<34bDDN6Zlf30QB<|SkYd=C0:gkDTH7VZ|4_A:RKMQH08DRQML?U^Z|4_A:RKMQ8C0:gkDTH7VI2@iNWR4k`L08DRQML?U^Z|4_A:RKMQ@UUh=BAL[;430QB<|SkYd=C0:gkDTH7V30YB<|[gQD6Sf;K7V1<59i6Z48<<_VeM08ERQMm>Tbi6Z48<<_Ve5Sf;K7V1<59HdNIk`<PY8I08ERQMm>Tbi6Z48<<_Ve=g@U0QQie|^30YB<|[gQD6Sf;K7V1<59LP94bZ;ELiV5T1f;[f=TDcTQ:kh>0<GU3<Q@FMYR;gcTQ:kh>0<GU5T1f;[f=TD|P<`NIe^QTR3<Q@FMYR;gcTQ:kh>0<GU5T1f;[f=TDcTQ:kh>0<GU3<Q@FMYR;gcTQ:kh>0<GU3<Q@FMYR;g|P<`NIe^QTJV<DI7g1PiZ|P<`NIe^QTR3<Q@FMYR;gLP94bZ;ELi6SaG[dF@PY<Y4NJ<YX0kFU3<Q@FMYR;gY4NJ<YX0kF5SaG[dF@PY<H<nJUf22<UQ3<Q@FMYR;gY4NJ<YX0kF5SaG[dF@PY<Y4NJ<YX0kFU3<Q@FMYR;gY4NJ<YX0kFU3<Q@FMYR;gH<nJUf22<U9U`CS955HgZH<nJUf22<UQ3<Q@FMYR;g"
  have h : ∀ j : Fin 22, Checked 14 (352+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps17 (i : Fin 22) : ∃ L, Checked 14 (374+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "LP94j:3gDK>c84Gm6:T7Jdhn|4Y:0M7Q3<Q@GIhVJcdhn|4Y:0M79c84Gm6:T7JI6QhZg@Ql@S3<Q@GIhVJcdhn|4Y:0M79c84Gm6:T7Jdhn|4Y:0M7Q3<Q@GIhVJcdhn|4Y:0M7Q3<Q@GIhVJcI6QhZg@Ql@S6gWU8E1Xk8I6QhZg@Ql@S3<Q@GIhVJcLP94j:;ELKV3?]HkY11ERijTaRP`^E7Q3<Q@GIYRKcijTaRP`^E7Q3?]HkY11ERLhY5K?=8XBT3<Q@GIYRKcijTaRP`^E7Q3?]HkY11ERijTaRP`^E7Q3<Q@GIYRKcijTaRP`^E7Q3<Q@GIYRKcLhY5K?=8XB<GW<F44f]j8LhY5K?=8XBT3<Q@GIYRKcLTH0j:Cc5K^c`]0W59FT^X:ZENUa><3PS43@GIJ^HcX:ZENUa><3Xc`]0W59FT^M6^5h|8aRdUS43@GIJ^HcX:ZENUa><3Xc`]0W59FT^X:ZENUa><3PS43@GIJ^HcX:ZENUa><3PS43@GIJ^HcM6^5h|8aRd5EA]b[<fQI0M6^5h|8aRdUS43@GIJ^HcLTH0j:3gDiVcLR1KXMbHAKX^H3_DWEPPS43@GIhV:gKX^H3_DWEPPcLR1KXMbHALVC<H3]C6;RS43@GIhV:gKX^H3_DWEPPcLR1KXMbHAKX^H3_DWEPPS43@GIhV:g"
  have h : ∀ j : Fin 22, Checked 14 (374+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps18 (i : Fin 22) : ∃ L, Checked 14 (396+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "KX^H3_DWEPPS43@GIhV:gLVC<H3]C6;J3e5KhUj|24LVC<H3]C6;RS43@GIhV:gLP94j:;ELKV5d1G8U[Jc9ThAJK?=X2BT3<Q@GIYRKcThAJK?=X2BT5d1G8U[Jc9|P>h2YLEK>Q3<Q@GIYRKcThAJK?=X2BT5d1G8U[Jc9ThAJK?=X2BT3<Q@GIYRKcThAJK?=X2BT3<Q@GIYRKc|P>h2YLEK>Q4?BKkY1E@R|P>h2YLEK>Q3<Q@GIYRKc30aHJ^6g:dDSf;3a8WAERX`|8kP9TEiN086CcehFQVX`|8kP9TEiFSf;3a8WAERJdNI86i<ZBL086CcehFQVX`|8kP9TEi65V5I7<Q|:g30aHJ^6g:dDSf;3a8WAER3019=fR]L^N6gSPI0W]JAdXj<MQPkA`L088YaF|UcedXj<MQPkA`L6gSPI0W]JAchN4<3h|E;J088YaF|UcedXj<MQPkA`T6EWY;4L?2V3019=fR]L^N6gSPI0W]JALP94bZKA=K^c:SJLO1D4Vd`|IZP`^EUQ3<Q@FM;ZIcd`|IZP`^EUYc:SJLO1D4VMFIDSk;PR`T3<Q@FM;ZIcd`|IZP`^EUYc:SJLO1D4Vd`|IZP`^EUQ3<Q@FM;ZIcd`|IZP`^EUQ3<Q@FM;ZIcMFIDSk;PR`T6V=C54f]Z<MFIDSk;PR`T3<Q@FM;ZIc"
  have h : ∀ j : Fin 22, Checked 14 (396+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps19 (i : Fin 22) : ∃ L, Checked 14 (418+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "LP94j:;ELK6Sd3CA1HNfZNdVgc4ZV4QP3<Q@GIYRKcNdVgc4ZV4Q0Sd3CA1HNfZHTNH::0ccFU3<Q@GIYRKcNdVgc4ZV4Q0Sd3CA1HNfZNdVgc4ZV4QP3<Q@GIYRKcNdVgc4ZV4QP3<Q@GIYRKcHTNH::0ccFeSflNV@eT84HTNH::0ccFU3<Q@GIYRKcLP94bZ;ELiV41A9ldfZ7Vc|CG<iV:8TQ3<Q@FMYR;gc|CG<iV:8TQ41A9ldfZ7VT88:QWfFm`T3<Q@FMYR;gc|CG<iV:8TQ41A9ldfZ7Vc|CG<iV:8TQ3<Q@FMYR;gc|CG<iV:8TQ3<Q@FMYR;gT88:QWfFm`LVMjR9gD1Q<T88:QWfFm`T3<Q@FMYR;gM0Z2i|9aVe=cI2?m6:D9QcXBgVC4RcTY3@E8W=9f|^cXBgVC4RcT9cI2?m6:D9QI>ChYg@Q:9|3@E8W=9f|^cXBgVC4RcT9cI2?m6:D9QcXBgVC4RcTY3@E8W=9f|^cXBgVC4RcTY3@E8W=9f|^I>ChYg@Q:9L6EjfLR@LV<I>ChYg@Q:9|3@E8W=9f|^L6@2j:KC5KV3_]:gH9P1EZ8^Je^=U1QPc0B@GIKZHcZ8^Je^=U1QP3_]:gH9P1ELh]Ei6;1<XRc0B@GIKZHcZ8^Je^=U1QP3_]:gH9P1EZ8^Je^=U1QPc0B@GIKZHc"
  have h : ∀ j : Fin 22, Checked 14 (418+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩

end LeapsInBounds.Proofs.ThreeColorFlag.Links
