module
import LeapsInBounds.Proofs.ThreeColor31Decode
public import LeapsInBounds.Proofs.ThreeColor31MapBase
namespace LeapsInBounds.Proofs.ThreeColorFlag.Links
set_option maxHeartbeats 0
set_option maxRecDepth 4096
public theorem maps20 (i : Fin 22) : ∃ L, Checked 14 (440+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "Z8^Je^=U1QPc0B@GIKZHcLh]Ei6;1<XB5aE[f]Y<84Lh]Ei6;1<XRc0B@GIKZHcHP9TbX3cVe]3bMJ[N@<2EJHY7J;5Q<|33<QD6MHf|^JHY7J;5Q<|[3bMJ[N@<2EM@^CKe3RAX23<QD6MHf|^JHY7J;5Q<|[3bMJ[N@<2EJHY7J;5Q<|33<QD6MHf|^JHY7J;5Q<|33<QD6MHf|^M@^CKe3RAXB3;m@KY8TQMM@^CKe3RAX23<QD6MHf|^HP94S^:aVG53XaBLeW9CRcTAgVa<Pc:23<QHdE9flZcTAgVa<Pc:23XaBLeW9CRH0=FR[n<IB43<QHdE9flZcTAgVa<Pc:23XaBLeW9CRcTAgVa<Pc:23<QHdE9flZcTAgVa<Pc:23<QHdE9flZH0=FR[n<IBLV<jf<V1LFAH0=FR[n<IB43<QHdE9flZHP94[>:aEK>3gFNHX`:dDchF6MYj|0`43<QHeA9^JcchF6MYj|0`<3gFNHX`:dDIhfb335FQV23<QHeA9^JcchF6MYj|0`<3gFNHX`:dDchF6MYj|0`43<QHeA9^JcchF6MYj|0`43<QHeA9^JcIhfb335FQVJ6gbX;EW50VIhfb335FQV23<QHeA9^JcHP942[l|EK^31A9=?jVXM|`>IC_=PBX13<Q@HUW]Jc|`>IC_=PBXY31A9=?jVXM"
  have h : ∀ j : Fin 22, Checked 14 (440+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps21 (i : Fin 22) : ∃ L, Checked 14 (462+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "M88:YiAg4]33<Q@HUW]Jc|`>IC_=PBXY31A9=?jVXM|`>IC_=PBX13<Q@HUW]Jc|`>IC_=PBX13<Q@HUW]JcM88:YiAg4]S5f9Kj]1D2=M88:YiAg4]33<Q@HUW]JcLP@6b^:e5K63VjBeIL3b4YP@6^CMA[>R34b@fEY^HcYP@6^CMA[>23VjBeIL3b4H`DGZ>SK@VP34b@fEY^HcYP@6^CMA[>23VjBeIL3b4YP@6^CMA[>R34b@fEY^HcYP@6^CMA[>R34b@fEY^HcH`DGZ>SK@V854b`MZ;JeAH`DGZ>SK@VP34b@fEY^HcMVc4XX8aEi^3;C3[6DQYMc`Tkcd=0I:ZcLV0559^:gc`Tkcd=0I:Z3;C3[6DQYMMHIJHeP:<][cLV0559^:gc`Tkcd=0I:Z3;C3[6DQYMc`Tkcd=0I:ZcLV0559^:gc`Tkcd=0I:ZcLV0559^:gMHIJHeP:<]K6VLOV^18CAMHIJHeP:<][cLV0559^:g@JR_0;=ga40bZlQBJ3DDdV0[RQ4^e5c3bZlQBJ3DDd@JR_0;=ga4`4HE<T`]^HN3PC9CbZ36W]S^=KhU59@<i2H4Z|l@FkM0L:IBFM`h|i2H4Z|l@Fk]S^=KhU59@<Md]I3_|81RI0L:IBFM`h|i2H4Z|l@Fk=G0S@UU7bJ_3PC9CbZ36W]S^=KhU59@<"
  have h : ∀ j : Fin 22, Checked 14 (462+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps22 (i : Fin 22) : ∃ L, Checked 14 (484+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "9BkV2990NKE7WjN5:C0]AVje8=0|VCB>AJgD891`K[Vje8=0|VCBF7WjN5:C0]AjhDg[@I2X=:AJgD891`K[Vje8=0|VCBfD_6Y1PeLBb9BkV2990NKE7WjN5:C0]A60BV:<lBUgf@72HlNJRD=BjQEZFD2kB`0@bDQQGZlfBjQEZFD2kB`@72HlNJRD=6j@0SgCCTZa0@bDQQGZlfBjQEZFD2kB`@72HlNJRD=BjQEZFD2kB`0@bDQQGZlfBjQEZFD2kB`0@bDQQGZlf6j@0SgCCTZAB?|BeRBHG26j@0SgCCTZa0@bDQQGZlfLP@6Z>3G=i^SMD1C8LW;ZXJ6G=19VbXS34b@eIhZ9gXJ6G=19VbX[SMD1C8LW;ZM|S:H2QkLAU34b@eIhZ9gXJ6G=19VbX[SMD1C8LW;ZXJ6G=19VbXS34b@eIhZ9gXJ6G=19VbXS34b@eIhZ9gM|S:H2QkLA5EchZ98aD6MM|S:H2QkLAU34b@eIhZ9gHP9TbX;aVG=CcR>;1EPFNJB6KK?M:QP03<QD6M9flZJB6KK?M:QP8CcR>;1EPFNIJFdI9X2db33<QD6M9flZJB6KK?M:QP8CcR>;1EPFNJB6KK?M:QP03<QD6M9flZJB6KK?M:QP03<QD6M9flZIJFdI9X2dbCCbHKkYC944IJFdI9X2db33<QD6M9flZ"
  have h : ∀ j : Fin 22, Checked 14 (484+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩
public theorem maps23 (i : Fin 22) : ∃ L, Checked 14 (506+i.val) L := by
  let data : List (List (ℕ × ℕ)) := witnesses% "kPb>T69BUkM7<4gUYK6h9l>Tk@Fe6ZPL7DfQd8AZ=_kPQh^|ECi`PgQL7R^5=6T1>;6Y8XIMa|6PIHg8jB5gmhNe43P:I>[6PIHg8jB5g1>;6Y8XIMa|7g[VH0D9cIM|R>@V8aEi>3gfNJ@@QB>TDIFTcnP`:ZSEd1b49^:gTDIFTcnP`::3gfNJ@@QB>IhffC32:DbYSEd1b49^:gTDIFTcnP`::3gfNJ@@QB>TDIFTcnP`:ZSEd1b49^:gTDIFTcnP`:ZSEd1b49^:gIhffC32:DbQT:cRLf74FAIhffC32:DbYSEd1b49^:g3PC9;`Z7>UUc42H7VlZ=E[:JiFQ@6dbK0L:I1Fm`Y|[:JiFQ@6dbSc42H7VlZ=ELV@0k`TG]YJ0L:I1Fm`Y|[:JiFQ@6dbKEA;g:4bPFN3PC9;`Z7>UUc42H7VlZ=Ee096kXBG<i^fL68AR=CU^nJMIH8<[c2i781=WUHYKcoPcBTKM[QT0X^L?D80VWEoPcBTKM[QTh781=WUHYKc0eUkQ21`l|J0HibQfDMX<MhNE;?<0JTJS@e|L[9N6430;G>dVZ3UIS@e|L[9N64MhNE;?<0JTZ3g[JiQ1@SD30;G>dVZ3UIS@e|L[9N64K4ZVUK=acPH0HibQfDMX<MhNE;?<0JT:`I0=BD=[;V1`|2Q6@G^];H[lJGR@=Q@"
  have h : ∀ j : Fin 22, Checked 14 (506+j.val) (data.getD j.val []) := by decide +kernel
  exact ⟨_,h i⟩

end LeapsInBounds.Proofs.ThreeColorFlag.Links
