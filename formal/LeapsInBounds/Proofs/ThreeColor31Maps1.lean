module
import LeapsInBounds.Proofs.ThreeColor31Decode
public import LeapsInBounds.Proofs.ThreeColor31MapBase
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
set_option maxHeartbeats 0
set_option maxRecDepth 4096
public theorem maps4 (i : Fin 22) : ∃ L, Checked 14 (88+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "RP@:Uf9A[iK4gfQiZ0Ea8OTJ|S20gFCN4gfQiZ0Ea8RP@:Uf9A[ikSDSMD0hfJbHPH4j|2CMi6Sf;7S0HFWATdVGZ|;6@B434S@WEHZ;gTdVGZ|;6@B4Sf;7S0HFWAHdNiH40cj<234S@WEHZ;gTdVGZ|;6@B4Sf;7S0HFWATdVGZ|;6@B434S@WEHZ;gTdVGZ|;6@B434S@WEHZ;gHdNiH40cj<RTflBUMa0BRHdNiH40cj<234S@WEHZ;gO:B6kP0e>iE44b>4FYJGcSJf>Le46:TB44b>4FYJGcO:B6kP0e>iMDcfQ[V`@QDRP@fQ`:EkJNDcfQ[V`@QDO:B6kP0e>iMDcfQ[V`@QDRP@fQ`:EkJnCAbH74Xf9_PP@ZK8SE<gNdZb096TaeeSJ^83c3V=4MdZb096TaeePP@ZK8SE<gNDc5IHN`|QXSFE68aP<^^NDc5IHN`|QXPP@ZK8SE<g644BM3I:SI_SdE68aP|^>NDc5IHN`|QXSdE68aP|^>644BM3I:SI_SJ^83c3V=4MT^b096TeeaSJ^83c3V=4544BM3I:SI_UPXXA>;aEKFDR07VNKGT<OFUh^T1@;b[445=bI9^JcOFUh^T1@;bCDR07VNKGT<RB4h`dKkRTY445=bI9^JcOFUh^T1@;bCDR07VNKGT<OFUh^T1@;b[445=bI9^Jc"
  have h : ∀ j : Fin 22, Checked 14 (88+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps5 (i : Fin 22) : ∃ L, Checked 14 (110+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "OFUh^T1@;b[445=bI9^JcRB4h`dKkRTicZ4gU<0JANRB4h`dKkRTY445=bI9^JcVP@|RV3e|GnDXlL2FD^=H1<LiF_|4HX8PQ;gjUU035W2UWC`Rb]1c44REdLXVmbW2UWC`Rb]1c44REdLXVmb1<LiF_|4HXhDXlL2FD^=H1<LiF_|4HX`44REdLXVmbFPH4Z>3eLi>A`T9KeY23N1FF_4kQT`:8`bjUH?T4F192V<I[>EH`c24S@eIXV;g92V<I[>EH`c24S@eIXV;g1FF_4kQT`:8A`T9KeY23N1FF_4kQT`:`24S@eIXV;g30B]H4lj]hTTbmJ7Va0BAXX:61dUk;=L0@Z5SPG_5WXX:61dUk;=TTbmJ7Va0BATD^Gk`<6@:J0@Z5SPG_5WXX:61dUk;=45Ea8P^LOYQ30B]H4lj]hTTbmJ7Va0BA3023EfYhdjSD0b@WElZ=VYDNk4Yb^H4H0@HXb>5WFOYDNk4Yb^H4PD0b@WElZ=VT2@6j|RG]aL0@HXb>5WFOYDNk4Yb^H48UbKW8Ef5S03023EfYhdjSD0b@WElZ=V30DY@6kh=k2Sf;7b0HNUAZXc:]i=4HBL0P:5bH7_IGZXc:]i=4HB4Sf;7b0HNUAHdNi@60c[<J0P:5bH7_IGZXc:]i=4HBD5MFY=_Q0CR30DY@6kh=k2Sf;7b0HNUA"
  have h : ∀ j : Fin 22, Checked 14 (110+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps6 (i : Fin 22) : ∃ L, Checked 14 (132+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "30B]@Vlh]JTC0SXmbGR6E[:Bi]]l`H0I0@Z5bT7_ES[:Bi]]l`H0QC0SXmbGR6EL2H4]GnBdXJ0@Z5bT7_ES[:Bi]]l`H0IEA:_]U763830B]@Vlh]JTC0SXmbGR6E3P@YDF[;L>V5<BDfA=SY^Y`EC^;kX94H04:UbJMQcaY`EC^;kX94P5<BDfA=SY^|PARb>ZI<eM04:UbJMQcaY`EC^;kX9485^JbMI7=Q03P@YDF[;L>V5<BDfA=SY^DP@VR|l@^GUBGgbPUj44:?8^3IAm|9QR24bDTU7bmZ?8^3IAm|9QRBGgbPUj44:?8^3IAm|9QR24bDTU7bmZDjjF6|DWP@Y54b@UMHZ;g9Pf:IaCiTRQQ>K@=WXHe1]P@6Z|3CMiVQ>K@=WXHe19Pf:IaCiTR91dF9;N:WD<]P@6Z|3CMiVQ>K@=WXHe19Pf:IaCiTRQQ>K@=WXHe1]P@6Z|3CMiVQ>K@=WXHe1]P@6Z|3CMi>1dF9;N:WD<<dI3Zi45[>81dF9;N:WD<]P@6Z|3CMi>PQILj:=C5<^JNe:9k64T@0<BA1^=OVV^JNe:9k64T8PQILj:=C5<2PA::`]icdT38C@UMhV:gIh6eLU9Pb>b3MUeL^::1<L0I2Z|3gDif3MUeL^::1<Ih6eLU9Pb>:3gXV[<1DfAL0I2Z|3gDif3MUeL^::1<"
  have h : ∀ j : Fin 22, Checked 14 (132+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps7 (i : Fin 22) : ∃ L, Checked 14 (154+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "Ih6eLU9Pb>b3MUeL^::1<L0I2Z|3gDif3MUeL^::1<L0I2Z|3gDi>3gXV[<1DfANX[|VcEA9P93gXV[<1DfAL0I2Z|3gDiN049]SJMQba|@=GI2Pkb>b3MUeL^::1<3P8YMD[;D>f3MUeL^::1<|@=GI2Pkb>R5Zi:C0LGfA3P8YMD[;D>f3MUeL^::1<NX[|VcEA9PI049]SJMQba|@=GI2Pkb>J0P:5bLFciFJhFG8Ta^RBd3EfQi8@|]b30DY@VcJ>gb3EfQi8@|]bJhFG8Ta^RBD3gj2Q<fEDR30DY@VcJ>gb3EfQi8@|]bNXb><71R]EN0P:5bLFciFJhFG8Ta^RB434b@eIHZ=_MJNEH29A[XSU^=KGAH6b0HP@6Z>3C]iUU^=KGAH6b0MJNEH29A[X[Cc[2C89J5MHP@6Z>3C]iUU^=KGAH6b0MJNEH29A[XSU^=KGAH6b0HP@6Z>3C]iUU^=KGAH6b0HP@6Z>3C]i]Cc[2C89J5M|d]Ik:2c@6XCc[2C89J5MHP@6Z>3C]i5443IbE<ZKWShV:8a@^M<MdZbH7V@G1aPPH8C^RAMkLdZbH7V@G1aShV:8a@^M<M4gD196b]SYPPH8C^RAMkLdZbH7V@G1aShV:8a@^M<MdZbH7V@G1aPPH8C^RAMkLdZbH7V@G1aPPH8C^RAMkL4gD196b]SY"
  have h : ∀ j : Fin 22, Checked 14 (154+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩

end LeapsInBounds.Proofs.ThreeColorFlag.Links
