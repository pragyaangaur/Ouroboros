import Collatz.Community.Ledger.TowerJumpLevelFourCore

/-! Certificate pieces c13, c14, c15, c16, c17, c18 for the level-4 tower jump. -/

namespace CollatzConjecture.TowerJumpLevelFourPart3

open TowerJumpLevelFourCore

set_option Elab.async false

def c13 : Cert :=
  (Cert.two (Cert.two (Cert.three (Cert.leaf "a#") (Cert.two (Cert.leaf "IAp") (Cert.two (Cert.three (Cert.two (Cert.leaf "I(;L+nP:jqku(P?55+eTDGjk62m:^Epa.a7H4(-U5$9N*<l3j") (Cert.two (Cert.leaf "IZ`h`,eT)iP1$M+nDwa7715f33:C4?") (Cert.leaf "I(;L+nP:jqku(P?55+eTDGjk62m:^Epa.a7H4(-y#OeTG)P15>,$9H{0:G%VM$6.a20mi(0j7#kHG)40v9,eT)iP1$M+nDwa7715f33:C4?"))) (Cert.two (Cert.two (Cert.leaf "IZ>76L+n4X0?EEa1M#@0P0Iy#OeTG)P>9O7gC4:i(R6,@0A_):d>$,$W?E_)49dz}4(VO]~99,@S)o,KW3`1F==ApB;6,OgG43GM97Ho)(Zd+,.af300mC?b") (Cert.leaf "IZ`u9dz}%M+nDU57d200c%ApB;,.aR8G!D33VL#$MT!iA_j#$KxgCC?#<34?")) (Cert.leaf "IZ>76L+n4X0?EaMN*<^_!U5$9N*<l3j")) (Cert.two (Cert.leaf "IZ>76L+Fo4X0?EaMN*<^_!U5$9N*<l3j") (Cert.two (Cert.leaf "IZ>76L+Fo4X0?EEa1M#g(P0Iy#OeTG)P1$9qknc)C=jKx662?E_X4G>159762m0=G^Ep!Y$,$.7FP0Q%M+nDR,eW)S)=C17H4?") (Cert.leaf "IZ`u([9F4G(R$#$97Ho3D0I,.a&19,$hPiG(-B,.[,#5H0mVu(y2j#O])D!X~$MT!^pa511vgC0D-B,.K,O])(33M+nDR,eW)S)=C17H4?")))) (Cert.leaf "IZj#b"))) (Cert.two (Cert.two (Cert.leaf "IZj#b") (Cert.three (Cert.leaf "IZM7xHC?#<)Cj") (Cert.leaf "!;r+n444V#eH449#58:4lVLrFo4P?$#e#$hP40yd1zX0C%VRMHCi::YtDSx+6q8G}:(R5LHc`51sSD){M/$u3(3?#") (Cert.leaf "I(;L+nP:j6+.@XD-,.78Cj"))) (Cert.leaf "IAp"))) (Cert.three (Cert.two (Cert.leaf "I=?") (Cert.two (Cert.three (Cert.leaf "I=>7xHC?#<)Cj") (Cert.leaf "!;r+n444mj#g(R5>W):4CV191eTG=wEB;$#5|:0C?b") (Cert.leaf "I(;L+nP?*B;.@XDI,.a&8Cj")) (Cert.three (Cert.leaf "I(;L+nP?*B;.@XDI,.a&8Cj") (Cert.leaf "I=>7xHC?#<)Cj") (Cert.leaf "!;r+n444V#eH449#58:4CV191eTG=wEB;$#5|:0C?b")))) (Cert.leaf "a#") (Cert.two (Cert.leaf "I=?") (Cert.two (Cert.three (Cert.two (Cert.leaf "I=^") (Cert.leaf "I=`$9knciV6,$vH0P4=,K,#@X(^")) (Cert.two (Cert.leaf "I=`9,eT)ioM715f33:C~>Lz(^EEEEE![6,$hPw-BU55H33^") (Cert.leaf "I=^")) (Cert.two (Cert.leaf "I=^") (Cert.leaf "I=`$9knciVR9gC(Cja5rn43=0jL+$.#$uQocx97662?E_?_~$#O7TXD}I,#L9,$N*<w-3=~$6+$#O])D3D)V67FD:jKdz}Pr+Lz(^EEEEE![6,$hPw-BU55H33^"))) (Cert.leaf "I=Mr+tD:44`#Odz)X(ynG,OO$N*<4Z)%ApB;#59|D=)99$MHC(C1z0CGY7ds?_%VtD0-=,K59N*<l3mU55gl3j"))))) (Cert.two (Cert.leaf "I(?") (Cert.three (Cert.leaf "a#") (Cert.two (Cert.two (Cert.leaf "I(%j") (Cert.leaf "I(r+>tD:44`#Odz)X(yn%V,eN*<Gi4`#59|D=)99$MHC(C1z0C4U$M#@0P:%VK2j6+HCDi>R8c:>7q8G^pa9HU>62m:4Cwa961RF40I(j71R|l00-`59N*<l3j")) (Cert.leaf "I(U>Mu(wEEEpa&M>5H3Cl4M+>HG(4wad>9WQXiG;>5>nG?Ep![66W0QCCj")) (Cert.two (Cert.two (Cert.leaf "I{[>62m:wEa$,KH=)UHCj") (Cert.leaf "I(U>M9F4DwEEEpa&xW)m)D>1vzCZ0M#5FcDi>R,#Oz03(C0Y#$to)^pB;|=,KH=)UHCj")) (Cert.two (Cert.leaf "I(%j") (Cert.three (Cert.two (Cert.two (Cert.leaf "I(4j") (Cert.leaf "I(4>,$9u=(?EEa,$9z=(VeH`z==jK1,.a&8lc3=,K1LgC^_=[11$v8:m}0-B,.[vFc}Q?")) (Cert.leaf "I>7T(D0;>$#g(D},$,$d+T-(0C11#L#eT)43=0I[1v8:)?Ea&$,g{%Q?")) (Cert.leaf "I(Rkn%V,eT)(m~>#g(PDR617gC4X(j7k6W00:oVkFo^pa591W0c4:Yd200^paOsS0Y9z=P?5d#@0Gm,q8Cj") (Cert.leaf "I(%M+6>HG::,KH=)UHCA")))))))

theorem c13_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 104 :=
  check_sound hp hb c13 192 104 (by decide +kernel)

def c14 : Cert :=
  (Cert.leaf "b")

theorem c14_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 168 :=
  check_sound hp hb c14 192 168 (by decide +kernel)

def c15 : Cert :=
  (Cert.leaf "I?")

theorem c15_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 32 24 :=
  check_sound hp hb c15 32 24 (by decide +kernel)

def c16 : Cert :=
  (Cert.leaf "-?")

theorem c16_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 64 16 :=
  check_sound hp hb c16 64 16 (by decide +kernel)

def c17 : Cert :=
  (Cert.leaf "b")

theorem c17_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 48 :=
  check_sound hp hb c17 192 48 (by decide +kernel)

def c18 : Cert :=
  (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "-(ML1>nwE_0>1dhPX9$MHC(C1z0GIU5u49#O])`v8:04D>1v,KgC=)ZDRtD)?pa7$,@SG}[d,$hP=U5H3Gydz}CG[R8^_(R9F`5H3(:U5g%QCj") (Cert.leaf "-(?")) (Cert.two (Cert.leaf "-(?") (Cert.leaf "-(r+>,kHG)(:4449#O57KH(0:C449#k#g(PC4`,.;&HG30U5H3Cj")) (Cert.two (Cert.leaf "-(M>L+7T(4cSM.a&|^pa$tD(4D>1v,KH=)ZDRtD)?pa7$,@SG}[d,$hP=A_j#e#O])40yd1F=}C%V6$W)Pj") (Cert.leaf "-(?"))) (Cert.three (Cert.two (Cert.two (Cert.leaf "-=>1>HGSMW)?pahPj") (Cert.three (Cert.leaf "-([k$uD4SRHwa$#kHG)`8Pj") (Cert.two (Cert.two (Cert.leaf "-=)j") (Cert.leaf "-=)r+17TS49,@S)49/6kHGl0^")) (Cert.leaf "-=V5L>gCG(Gj51>17TSDR,@S)m):j65k62m:G3ja.$9F4Cj")) (Cert.two (Cert.leaf "-=V5L>HG(Gj5>9WQXD^") (Cert.leaf "-=jLMFD!49tD)~$6M$v8::3A_%VKd9z=(cCja5#OzXDVe1d20XCD[5,g{o0Gj571d+gCl=3~$,O])(GY7H17gC4:m~$#OWSojL#LgCC:(0[9ed200ci0U5#5LHci(CV16sXm,#$hPj")))) (Cert.leaf "-=;>kOz0DP?EEIY66v8:Q0S>1#58:(3V1>HGSMW)?pahPj")) (Cert.two (Cert.leaf "-=[1>9u=4DiV667H43?Ea5+#@0P{>1#58:(3V1>HGSMW}-[1K#@04C?_BY69N*<ll3j") (Cert.two (Cert.leaf "-=>1>HGSMW}IYLHcSy,#5$u43{j711K#@04C?_BY69N*<ll3j") (Cert.three (Cert.leaf "-([O]G(`5rK62m)(:P1e$6z:GGjf30[>HGSMW):YFDMK|40A_!Y69N*<ll3j") (Cert.two (Cert.leaf "-=V>vH0G,kHG)(^") (Cert.two (Cert.leaf "-=)9$,kHG)(^") (Cert.leaf "-=)j"))) (Cert.leaf "-([OF=G(Mdf3XPj")))) (Cert.two (Cert.two (Cert.three (Cert.two (Cert.two (Cert.leaf "-=)j") (Cert.leaf "-=)r+17TS49,@S)49F49K#$9WQ(:=x#@043^")) (Cert.two (Cert.leaf "-=jLMT!4C1k67MT!4X?E-`5$.aF(::C11>6qW3(CC(C171MFD!w_`5$tD4C1>,$,K$62ml^_)GM$,$9|`H{(C(VO197T=Z03ja7#51q62m)X4:(Y$6R8^E-)~$6O1W0A_}~Hcd6$uc[>HGSMW}-,.eH4(^") (Cert.leaf "-=0YH%Ap![]x#@043^"))) (Cert.two (Cert.leaf "-=V>,$9tD)C(:y#$#$Wm}40[]x#g(43^") (Cert.leaf "-=jLMT!49tD)~$6K5+z(G03ja79u=4Zj6+,tCP?e16+u(=)m,#O167H43CC(%VM962m)DRd1zX0%A_49K6+v8:X040yqq,@S},@S(0jL+1#@0CC?#_(0[$611s0G)G[q8G)Cj")) (Cert.leaf "-U5knG)ZV9.a#@0G)uG!M117T0S>1#5|:}3j")) (Cert.leaf "-=>1>HGSMW):YFD(M2jq8GA_!Y69WQl3j")) (Cert.two (Cert.three (Cert.leaf "-ApI;>OL|w_}j$9F440[q8G)Cj") (Cert.leaf "-U5kn%V,eT)(:C0V$97FD=^pa5$R1W0G)uc[>HGSMW)?pI[17T0S(>1#$.78CX03j") (Cert.two (Cert.leaf "-ApIYL1sSIP:Y6.5FG!}j$uc[>HGSMW):YFD(M2jq8Gwa7H4(4?") (Cert.leaf "-w"))) (Cert.three (Cert.leaf "->L+z(4c00j7RO11f3:=(3?#_U>,eT)(:y#$dN*<=X49,#LHlS%ApB;#LHC:(x+Lv8:X(:ojK97N*<G)D!,q#kHG)`84c[>HGSMW):YFD(M2jq8Gwa7H4(yn,K,eT)(3%j") (Cert.leaf "-=;L+7OsS=04%V#$6FA_P?5,$9R8c)C{>1#5W)G)Cj") (Cert.two (Cert.leaf "-ZM1>HGSMW)?pI[17T0SR9z=o3ja$,$,q5FlG3j") (Cert.leaf "-U5knG)Z`9.a#@0G)uGIx117T0S>1#5|:}3j"))))))) (Cert.two (Cert.three (Cert.two (Cert.two (Cert.leaf "-4>Mkz(P:0M,tCP?Ep*avzC(;>gCG(>1F=(`eHDi911,KFPCUO5H}C:0I,#L#@04QA") (Cert.leaf "-4j")) (Cert.two (Cert.three (Cert.two (Cert.leaf "-DY5MHC(40vzCApa&,O>nZ`u=,K,K$W)i(o00MR,$N*<w-0m,q78U9|D)m%ApB;.[W0%Qij") (Cert.two (Cert.leaf "-%Ap") (Cert.leaf "-DY5MHC(40vzCApa&,O>nZ`u=,K,K$W)i(yFo(j71#$9F4CCCZ,q78U9|D)mD!j6+.[W0%Qij"))) (Cert.two (Cert.leaf "-oYv>|Z3(0R1v8:}Xj") (Cert.two (Cert.leaf "-oj#") (Cert.leaf "-oM>5W)=mV9F4DCjaO1R8GI=jK166+|=QXj"))) (Cert.leaf "->L+z(4c0y.a&5Fl^EE-U5knG)9#O1N*<(Z)4%V#OWS40[.a9H{(^paOMW)?E-!C?b")) (Cert.leaf "-~>LL+nP?<0M#$,$to:)C?EEE5ku(PC?6L1>tD:U5g%QG(Cjak5H3C%j"))) (Cert.two (Cert.leaf "-~5+>HG(Gj$M+O]D4Zjq96eHD):DZjq115gl0=Cja59eTocj65keTDPApIYW}3?$#$hP%j") (Cert.leaf "-%r+L+7T(4cSM.a&|^pa$tD(MT!G)96+$.a20:S)4`#5uC4y,kHG)(:x617T0:0Id+1.aN*<=}C496$W)P%A")) (Cert.two (Cert.two (Cert.leaf "-4j") (Cert.three (Cert.two (Cert.two (Cert.leaf "-4%j") (Cert.leaf "-4`q8^")) (Cert.leaf "-4U>N**<)^")) (Cert.leaf "-49,kHG)iA") (Cert.two (Cert.leaf "-4>LM1F=(wE_0R$99#@04P19F4GP?E*;+$R9F4D!^EE_U$u9dz)Vv8:X(yN*<cxOW0oD3?615rnP~5+q6s0:)(0:3ja$#ktD:U5g%QC%A") (Cert.leaf "-4U>N***<4?")))) (Cert.two (Cert.three (Cert.leaf "-yL1>FowE-B=)Vv#eT)D!,q6+1W0l(^EB;df3XP%j") (Cert.leaf "-~$xMT!4i:j67$,$,@0=0GV9OsSi(R6L5H3%QD)j") (Cert.two (Cert.leaf "-DR,kHG)ij") (Cert.leaf "-D?"))) (Cert.three (Cert.leaf "IYT(GU5,g{R5rnPi(j7$tDG0R#LHC:C?b") (Cert.leaf "-D;>$R9F4D!^EEEpa$x7H%Ap![]{ReHD(i97R8cj6v8:33ij") (Cert.leaf "-%r+17H4?_B4~$61q,@S)X=jL#@0P(DY5qtD)SCAp![,g(M#O])P?<V5g%QC%j"))))) (Cert.leaf "-^")))

theorem c18_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 112 :=
  check_sound hp hb c18 192 112 (by decide +kernel)

end CollatzConjecture.TowerJumpLevelFourPart3
