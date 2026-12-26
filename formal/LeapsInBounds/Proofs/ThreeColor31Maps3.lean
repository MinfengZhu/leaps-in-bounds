module
import LeapsInBounds.Proofs.ThreeColor31Decode
public import LeapsInBounds.Proofs.ThreeColor31MapBase
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
set_option maxHeartbeats 0
set_option maxRecDepth 4096
public theorem maps12 (i : Fin 22) : ∃ L, Checked 14 (264+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "cTYI<YBgcPHVML7`ZbT8ELP94j:;ELKNVML7`ZbT8ELP94j:;ELKNV<=S9EjN64c|Sk0FEV4YJV<=S9EjN64LP94j:;ELKV3<Q@GIYR;gMH<KIeQZc28Ue77`F:Uh8LP94j:;ELi>Ue77`F:Uh8MH<KIeQZc2X3SI;[>DMF0LP94j:;ELi>Ue77`F:Uh8MH<KIeQZc28Ue77`F:Uh8LP94j:;ELi>Ue77`F:Uh8LP94j:;ELi^3SI;[>DMF0Y|nh0fBY47Y3SI;[>DMF0LP94j:;ELiV3<Q@FMYR;gITab3[Vh@Q5U^=`1EH>RMLP94bZ;ELi6U^=`1EH>RMITab3[Vh@Q=S<FNHe47:|LP94bZ;ELi6U^=`1EH>RMITab3[Vh@Q5U^=`1EH>RMLP94bZ;ELi6U^=`1EH>RMLP94bZ;ELi>S<FNHe47:|Xd]1>X2cA|;S<FNHe47:|LP94bZ;ELi>34B=DNX]|fIXBhYeLA;>H6gj6`ID=2VIP@ZQb3]UeN6gj6`ID=2VIXBhYeLA;>83E2?]V;Ja1IP@ZQb3]UeN6gj6`ID=2VIXBhYeLA;>H6gj6`ID=2VIP@ZQb3]UeN6gj6`ID=2VIP@ZQb3]Ue>3E2?]V;Ja1chFg0>SZA`<3E2?]V;Ja1IP@ZQb3]UeVS43@GIJ^HcH4K^Fi]8<QP6gH2Q^f93E"
  have h : ∀ j : Fin 22, Checked 14 (264+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps13 (i : Fin 22) : ∃ L, Checked 14 (286+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "LTH0j:Cc5KV6gH2Q^f93EH4K^Fi]8<Q0SHce:_5Q94LTH0j:Cc5KV6gH2Q^f93EH4K^Fi]8<QP6gH2Q^f93ELTH0j:Cc5KV6gH2Q^f93ELTH0j:Cc5K6SHce:_5Q94dh6C8de>IX2SHce:_5Q94LTH0j:Cc5K638aPEBfY;gMDIF|iTZcPH6g[JG05Uh8H096|Bb>MiN6g[JG05Uh8MDIF|iTZcPXS:cR=WDM64H096|Bb>MiN6g[JG05Uh8MDIF|iTZcPH6g[JG05Uh8H096|Bb>MiN6g[JG05Uh8H096|Bb>Mi^S:cR=WDM64chNEk2XX47YS:cR=WDM64H096|Bb>Mi^cHW0D59f|^I|ShZa=eH0Q5`A_R>DMYQM6k4PZ8aVeU5`A_R>DMYQI|ShZa=eH09SM4G=^Y638M6k4PZ8aVeU5`A_R>DMYQI|ShZa=eH0Q5`A_R>DMYQM6k4PZ8aVeU5`A_R>DMYQM6k4PZ8aVe=SM4G=^Y638|0>jEdQZ;=<SM4G=^Y638M6k4PZ8aVeU153LVDKcJR@JJZ==5ih4H2[`NB6hDFC@JJZ==5ih4P153LVDKcJRCH5fCb0WbJ2BCC]YY87W0CH5fCb0WbJR153LVDKcJRCH5fCb0WbJ2BCC]YY87W0<XHPcTJKFC4BCH^FY7;C05H0e8_AFSjB04BAcU6[H_"
  have h : ∀ j : Fin 22, Checked 14 (286+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps14 (i : Fin 22) : ∃ L, Checked 14 (308+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "5H0e8_AFSj2BCH^FY7;C02P@:J^dH5k=@I2=74=W:^fhFPDaaZ;XedVaY4>BaPefhFPDaaZ;X=@I2=74=W:^Vf<>U`A:6|n68C@UU:^7gOJV|[P@fLDlCcX^i8@M1IOJV|[P@fLDl68C@UU:^7gOJ6e=71Z;8kV0a@UQKZ7gOJV|[P@fLDl3gX^i8@M1IOJV|[P@fLDlV0a@UQKZ7gOh6e=71Z;8S34b@UMXV;gIJ62I:k8Dc=5^YbMI75S0LP@6Z|3eLi>5^YbMI75S0IJ62I:k8Dc=Cc@8CI7QJ^LP@6Z|3eLi>5^YbMI75S0IJ62I:k8Dc=5^YbMI75S0LP@6Z|3eLi>5^YbMI75S0LP@6Z|3eLi>Cc@8CI7QJ^Y`=E^;kXH48Cc@8CI7QJ^LP@6Z|3eLiV38a@GI:^IcIdEhY=lb2XP645a=VjNV<L096j:Ca=KV645a=VjNV<IdEhY=lb2X8S^2?]QGF05L096j:Ca=KV645a=VjNV<IdEhY=lb2XP645a=VjNV<L096j:Ca=KV645a=VjNV<L096j:Ca=K>S^2?]QGF05dPX8^aDgcT9S^2?]QGF05L096j:Ca=K63<QPDFWelZI61kT=mf2XP4eL1J|bICRHP94Tbj|VGU4eL1J|bICRI61kT=mf2X8c8HW|YgF05HP94Tbj|VGU4eL1J|bICR"
  have h : ∀ j : Fin 22, Checked 14 (308+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps15 (i : Fin 22) : ∃ L, Checked 14 (330+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "I61kT=mf2XP4eL1J|bICRHP94Tbj|VGU4eL1J|bICRHP94Tbj|VG=c8HW|YgF05TXV;@SE>KB<c8HW|YgF05HP94Tbj|VG]3Ef1Q<HZlfI`TZchEk0TQdZL3b4GIDRMXb>8T1CUgVdZL3b4GIDRI`TZchEk0T93VDM6_J7P<MXb>8T1CUgVdZL3b4GIDRI`TZchEk0TQdZL3b4GIDRMXb>8T1CUgVdZL3b4GIDRMXb>8T1CUg>3VDM6_J7P<TFUK@Vh:SB<3VDM6_J7P<MXb>8T1CUg^fB6fGFQ`:<9^MJ<I]<@X074b@UMhV:g9^MJ<I]<@XXfB6fGFQ`:<hP@6Z|3gDiV18fL1EKcHZ5ha@ZdCf4j`D3J6hJl=TDVJ@c0GS_QTZ0?6BUNbV@7<0aV;XJK6C]0?6BUNbV@7<0aV;XJK6CeD3J6hJl=TD5ha@ZdCf4j`D3J6hJl=TD<0aV;XJK6CE442EHNfdjbR2@:RkE7l|4TQ9gW^25@=RP@X2ccVFG6TQ9gW^25@=R2@:RkE7l|4TQ9gW^25@=RP@X2ccVFGFD0BAL_jPWUIP@VRbc@Ug>C0J_lDTTWQ||;AFk=0BV:34bDDN6Zlf||;AFk=0BV:C0J_lDTTWQI2@kUWRTl<<34bDDN6Zlf||;AFk=0BV:C0J_lDTTWQ||;AFk=0BV:34bDDN6Zlf"
  have h : ∀ j : Fin 22, Checked 14 (330+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩

end LeapsInBounds.Proofs.ThreeColorFlag.Links
