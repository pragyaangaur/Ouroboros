import Collatz.Community.Ledger.TowerJumpLevelFourCore

/-! Certificate pieces c0, c1, c2, c3, c4, c5, c6, c7 for the level-4 tower jump. -/

namespace CollatzConjecture.TowerJumpLevelFourPart0

open TowerJumpLevelFourCore

set_option Elab.async false

def c0 : Cert :=
  (Cert.leaf "A")

theorem c0_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 2 3 :=
  check_sound hp hb c0 2 3 (by decide +kernel)

def c1 : Cert :=
  (Cert.leaf "!j")

theorem c1_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 16 4 :=
  check_sound hp hb c1 16 4 (by decide +kernel)

def c2 : Cert :=
  (Cert.leaf "!%A")

theorem c2_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 32 12 :=
  check_sound hp hb c2 32 12 (by decide +kernel)

def c3 : Cert :=
  (Cert.two (Cert.two (Cert.leaf "!Ap") (Cert.three (Cert.two (Cert.leaf "!Z?") (Cert.two (Cert.leaf "!ZU96+HC44VL>gCG(^paO>17TSDR,@0R|lXPj") (Cert.three (Cert.two (Cert.leaf "!Z`9F4D[9N**<)=)~>n4`q61W0=X(`OL5H3l0o?") (Cert.leaf "!Z^")) (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Z`9F4D[9N*<l4U>n,K,O])(3DR6W00o?")) (Cert.leaf "!ZML+17TS49,@S)D!,qFP:jqeHD(MFD!U551OsS)(yW):d>HG)S(y6+1dF(Xl(i911KW3X?")))) (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!Z`9F4D[9WQ4U>n4`q6z:}49,$9tD)C(j7L1W0C0cxe7HD!)U95W)=)i0I>11v8:)?E![N*<(%Q?") (Cert.leaf "!Z^")) (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Z`9F4D[9WQ`H(o?")) (Cert.leaf "!=[7TS%V,@0R|^")) (Cert.leaf "!ZUkKF4(:^p!Y5g%Q4(>1v,@S(mjL1,O])Z0C`7116d2003?***<4D[9F4G(U9665H}0G3j")) (Cert.leaf "!Z?")) (Cert.two (Cert.leaf "!Z?") (Cert.two (Cert.three (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Z`9N*<^")) (Cert.two (Cert.leaf "!Z`9W)?") (Cert.leaf "!Z^")) (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Z`9W)?"))) (Cert.three (Cert.two (Cert.leaf "!Z(Y9O17T00oP?5L1sSICV1#k|ZG!j#$96s0:G(R9eN*<GXPj") (Cert.leaf "!ZUktD:^p!Y5g%Q4(R#OMT!Z^E-j#$#e$,@SG)9W)?")) (Cert.leaf "!ZUktD:^p!Y5g%Q4(>1,$9$tDCCZjL1,OF=)Z0Cy66,OF=)9$tDCC?.p***<^") (Cert.leaf "!ZUktD:^p!Y5g%Q9,@S)49W)?")))))) (Cert.two (Cert.leaf "!=?") (Cert.three (Cert.two (Cert.two (Cert.three (Cert.leaf "!=>11>FoZj6+RH(I(CC?#**aR|^") (Cert.two (Cert.leaf "!=(?") (Cert.two (Cert.leaf "!=(Uk6eTc:^pa9q5FlCD(>1#Os04(3j") (Cert.three (Cert.leaf "!=(>71,Os0PXCj") (Cert.leaf "!=(x+K|40Pj") (Cert.leaf "!Ukn^_)9$911f3:(IGA_jL1$.#$uQD=)99995H3(0:0Cy6R$97T=c3%Ap![.61s0~H^paz)?")))) (Cert.leaf "!=>11>nZj6+RgC(I(CC?#**aMdrn%A_0l(YgC`1#$KgCi(S!d+.a20:(%ApB;.a9R8c)C:(R5O7T04`q|CD(MF`u=(4Vd95H3(3V7MHC(S=jK11,$MT!(00mjqvxHC?#<0m[162?E-{(j711,eH4C0-!d+765H}33?")) (Cert.three (Cert.leaf "!=(;L+FoP?5L>gCG(GU9v8:0`OsSiU$,@0M#@0P?p;#@04Q~5+kn^E-30j6>76+HC4VFD-B,.KtD33Cj") (Cert.leaf "!=(;L+N**<)GPj") (Cert.leaf "!Ukn^_)U$,K9|D:)UHGU$951z04=G[v65FC?p<D)DR.a&gC=0C?b"))) (Cert.two (Cert.leaf "!=ydrn%A_0U51#$d200:0^EpB;5,kn(:C0j6>1167H43%Q=>7/IYFD(40?Ea6qF403A") (Cert.leaf "!=%j"))) (Cert.two (Cert.two (Cert.leaf "!=%j") (Cert.leaf "!=`58?")) (Cert.two (Cert.leaf "!=U>,O])(:4M+1$,$W?EE-ii91u0=>7dd2000:Q,k$tDc(:,K7FDRtD)m%VL,OKHi:=C11e,q8C:Zcd15tDo~$#5gCS)=,KR$tDC:3yR9H(C:V5H)js?") (Cert.leaf "!=(;L+W):G(ML1q8G)C0Cja5s?"))) (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!=Mz(Z,qeHD(~$q11s0G!=}[,$d7FD}mwa7R8c03?#") (Cert.two (Cert.leaf "!==drKkncC?E<(j71695g%QiD![16>#@0P^_jq8G3j") (Cert.leaf "!==j#"))) (Cert.leaf "!=Ukv8:X49F4G[qknc)>n(3ja7.a20:(U$97qF40G!)DRdz}~$,.a1z030cYT(M2jL1tD!0G(0j76kNa20:}ApIY,K|cl3j") (Cert.two (Cert.leaf "!==YMeFDDw_0M#$62?_P?5K5FlPj") (Cert.two (Cert.leaf "!==j#") (Cert.leaf "!=M1F=(Z,qeHD(MFD!Cja511v8:):YL7T(G!04Cja#511KW3X?")))) (Cert.three (Cert.two (Cert.leaf "!=(RM+1s0A_Di911,#@X=0-,.7H=~$#58:G(VO9N*<lPj") (Cert.leaf "!=(?")) (Cert.two (Cert.leaf "!=(?") (Cert.leaf "!=(x+KkncCjaf3=~$#58:G(VO9N**<)=)Cj")) (Cert.leaf "!=Ukv8:X4(RL19F4G(c)V,$,kgCG)=0j719.a20:PZd+6>HG:0-,.7H(;>gCG(GU9v8:0`OsSiU$,@S%V,$.a162?E-^_I`555Fl33`6r+n4D)=jKHiV699N*<l:)Cj"))) (Cert.two (Cert.leaf "!=%j") (Cert.three (Cert.leaf "!=%M+KkncCjaf3=DRK,$toXiVM6,$hP(I(R5f3QG)=>7/IYT(40?Ea6q8G3A") (Cert.two (Cert.leaf "!=`$9u=c(Y$62mG(>1.a1.a&H=:03>9F4`qF404Z):[15gl0=xTIGj5O.a762mXmjL>gCG(G`9OsSi=x,$.a162?E-^_I`555Fl33o>7T(~$dRN*<C=?pIY,K|cl3A") (Cert.leaf "!=`$9u=cd>9H(c(C11695H3io>7/IYT(40?Ea6q8G3A")) (Cert.leaf "!=`9tD)o>7/IYT(40?Ea6q8G3A")))))))

theorem c3_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 28 :=
  check_sound hp hb c3 192 28 (by decide +kernel)

def c4 : Cert :=
  (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!=U5>Fo%V,eT)(:,K7|i4u0[>117T0SDR,@S)?pa7L5H3CXCj") (Cert.two (Cert.leaf "!=%j") (Cert.three (Cert.leaf "!=yMz(wEEaKM>HG(w-jqL9WQX0PA") (Cert.two (Cert.leaf "!=~5+1kFoCw_3ja5$61>FoZ}3jaL7T(~$dRF4Vq8Glwa7|(%j") (Cert.leaf "!=yMz(wEEpa&L+FoP?5#eT)D[ktD:C(-B,.K1d1F=)XG,$9WQ(%j")) (Cert.leaf "!=y6+|=)CA")))) (Cert.leaf "a#") (Cert.two (Cert.leaf "!=U5>n%V,eFD)(:(M#$d200:G!YR7TZP?5K1$N**<304%VMz(w_[1FU55H33lPj") (Cert.two (Cert.three (Cert.leaf "!=yMz(w_[1/tllPA") (Cert.leaf "!=yL7HDIM1zSA_j#O669H(w-IGj5O6v8:QPA") (Cert.leaf "!=`Lr7T(44cj6.$tocU$961s0C(4U$65H)VHGPA")) (Cert.leaf "!=%j")))) (Cert.leaf "!=?")) (Cert.two (Cert.leaf "!Ap") (Cert.three (Cert.two (Cert.two (Cert.leaf "!ZU>,eT)(:,K7|i4%V#eT)Pj") (Cert.three (Cert.leaf "!Zd+T->765u4:j620-YR8cSRO$6s00?pa&8%Q?") (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Zy#eT)P>$6M+nDPC?#pa&1d20X^")) (Cert.two (Cert.leaf "!Zy#eFD)P19,kn(mm,q9RF4:)`,$d200?_Dy2jq8GZV9F4`qF40yq8GCPV>gC%V6OgGim?pa&1d20X^") (Cert.leaf "!Z^")))) (Cert.leaf "!Z?")) (Cert.leaf "a#") (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!ZyL>HG(^Epa,e9|D)P19MHCi^")) (Cert.two (Cert.two (Cert.leaf "!Z`u=,KL7HDI%Apa&O6v8:Q4ij") (Cert.leaf "!Z`u=,KL7HDI%Apa&O6v8:Q4i91>L|A_:w-V5eHD4U$R8cd91s0=30~$#5+|w-Dj7O6sX:j6#b")) (Cert.leaf "!Z^")) (Cert.leaf "!Zr+eHDZ)`KR8c)i>61KW303(-!d+76s0?Ea2X?")) (Cert.leaf "!ZU>,eFD)(:y#$d200:Gvrn4mj#k155F%Q:G)(MK,@S)(md+61O]G:0-,#L1.a&8C=33VL>HG(^pak9WQXPj")) (Cert.leaf "!Z?")))))

theorem c4_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 92 :=
  check_sound hp hb c4 192 92 (by decide +kernel)

def c5 : Cert :=
  (Cert.leaf "b")

theorem c5_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 156 :=
  check_sound hp hb c5 192 156 (by decide +kernel)

def c6 : Cert :=
  (Cert.leaf "b")

theorem c6_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 60 :=
  check_sound hp hb c6 192 60 (by decide +kernel)

def c7 : Cert :=
  (Cert.two (Cert.two (Cert.leaf "!(%A") (Cert.three (Cert.two (Cert.two (Cert.leaf "!{j") (Cert.three (Cert.leaf "!{ML7FD(GI,.a1L|=[7TS(G)V#5$9F44C`1O]G=`|Dx+15W)A_3(j7,kgCG)(S[eTG,OK1s0=mCja517W}C^") (Cert.two (Cert.leaf "!(x+no)V,k6W00:0X?") (Cert.leaf "!{>16+kn^_)C?E*B;6k7T(4X:j6,$q8G:YKH(00-x11q8G)wB;9WQ0S(?")) (Cert.leaf "!{R9L+n43m,q1s0=`|D!,q6rnD03>9R8cj6MHCA_~95tDPD(j711$/B;HC?#<3i?"))) (Cert.two (Cert.three (Cert.two (Cert.leaf "!(=,K9L+n43j7ku(P0jKk62m:c40j$v8:j658?") (Cert.leaf "!(=?")) (Cert.leaf "!(UkL>Fo4c0ljO161F=?_0>1deTCX>,qFP:i(R6,O])A_}Ix176v8:3C=`$9$tDC4=xtD0I`55Fl3y6197FD=Z3?EpO$N***<^") (Cert.leaf "!(x+no)>6+K|40=311>u(Dyn(j71#5HS!Vu(y2j#Odf3X(Z?pIY#eT)`61W0=0Dy2j6+#LHC?#p<A_ZjL1MFD!wEa$6L5H3%QZU551>nA_}j5u49#O])4Dy895,$hP(PC>5v1sS0:C0d9xHC?#<)?")) (Cert.three (Cert.two (Cert.leaf "!(=[7xTI40v1u0CUeFDRKW3:)G:YKH(0VeTD{RO$d200=0>1N*<(C:[1q8G)wB;9WQ0S~>#$9z=iwEpa&,#LHlS?") (Cert.leaf "!(Ap")) (Cert.leaf "!(=Y,kHG)(SRO7FD0D!x1,@0R|lC^") (Cert.leaf "!(=Y,kgCG)(SRO7W}C^")))) (Cert.two (Cert.two (Cert.leaf "!(>z(`eHD(3?b") (Cert.three (Cert.two (Cert.leaf "!(=?") (Cert.leaf "!(>1F=(`eHD(31M7L7T(G!0C0j6111KW3X?")) (Cert.two (Cert.leaf "!(=,KLrn4P0V5#58:cV$91tD!:^pa9d2004(R6+#O])P0`5W)=)ZY62mVu(C~$K,.a&W3c(-I,.6+1d20X%Q?") (Cert.leaf "!(=?")) (Cert.two (Cert.leaf "!(=?") (Cert.two (Cert.leaf "!(=U5>n,K,O])(34`/a20S%j") (Cert.three (Cert.leaf "!(U>,@S:4=jL,K.a9H{iiC1$KF4(=x895FlD!Y62mS%V,$.a11F=X?pa7MHC(X?") (Cert.leaf "!Uf3j") (Cert.leaf "!(=M1L7HDIApa&16v8:QC^")))))) (Cert.two (Cert.leaf "!{j") (Cert.three (Cert.two (Cert.two (Cert.leaf "!{U96FZjL1MT!wE_):YFD(M/a1s0oV56s0S:49K,@V5H3lS(U>,$#eT)GIM76W003?.p") (Cert.leaf "!{RLrn4PSR5#58:c3?b")) (Cert.two (Cert.leaf "!{`O>nApa&1,tCCGoxK$MHC(C1z0X?") (Cert.leaf "!{%j"))) (Cert.two (Cert.leaf "!{>1L7HDIwEEp!Y7,K|clV95>nG0?E-%VK2j#$hPDU9R8c)D`O.af303i?") (Cert.leaf "!{U96W0S(Md+HC?#b")) (Cert.leaf "!(>1F=(`eHDiV>1,tCCCV7L7T(G!0ljO11KW3X?")))) (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!{U962m)DRd1zX0o[117,@S000SRO15FC:Z0U512j#O])cU9,q8C:49tD)%Q?") (Cert.two (Cert.leaf "!{%j") (Cert.leaf "!{yM17tD0SwEEa,O])=>7,q7Hoo=jK1,KFPC^pI[11v8:)?_V9,q8C:49tD)%Q?"))) (Cert.leaf "!{r+5$MT!G)wEEEB;$97$62mG=^pa5H)md+KH(X?") (Cert.leaf "!{r+$9,@S)49WQC^")) (Cert.leaf "!{j")) (Cert.leaf "!{Y$M>n4Z)CjaL.a20:(3ja789|%ApIYq8GGIY699H(CcjLOsSZ=jK16f3?<Vu{(ROgG{M.a&W34Q?")))) (Cert.leaf "!(j"))

theorem c7_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 124 :=
  check_sound hp hb c7 192 124 (by decide +kernel)

end CollatzConjecture.TowerJumpLevelFourPart0
