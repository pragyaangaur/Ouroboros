import Collatz.Community.Ledger.TowerJumpLevelFourCore

/-! Certificate pieces c19, c20, c21 for the level-4 tower jump. -/

namespace CollatzConjecture.TowerJumpLevelFourPart4

open TowerJumpLevelFourCore

set_option Elab.async false

def c19 : Cert :=
  (Cert.two (Cert.two (Cert.leaf "-^") (Cert.three (Cert.two (Cert.two (Cert.leaf "-DY96rnD0S0j76L#$62?_PA_0R5M62mmGj5eKgC(0:PjaK5H3ij") (Cert.leaf "-~kL+7T(4c0l,@0R9v8:0P?*;+MHC(:~$,KK,@S)(3D3?6>7FDRtD)?_YMT!P?*B;d+gCl{C116R8G-BY656s00waz3Q%j")) (Cert.two (Cert.leaf "-4j") (Cert.leaf "-49tD)A"))) (Cert.leaf "a#") (Cert.two (Cert.two (Cert.three (Cert.leaf "-~>#@0Py6L+n4X?pB;|==,K$95g%Q(:)VKkFocCjaf3(;>gCG(>1/;Hl(I{j776L5H3%Q^") (Cert.two (Cert.leaf "-D?") (Cert.leaf "-~5+1>FowE_3ja5$MMT!4ZQVH17$6FZGj5e,kn(?_}mj6+#e562m4XPja6+1v8:}3%j")) (Cert.leaf "-~>#g(Py6L+Fo4X?pB;|==,K$95H3(VO]DApB;6eHD)m`5g%Qij")) (Cert.leaf "-D[>M|=0:wEa95g%Qij")) (Cert.two (Cert.three (Cert.two (Cert.leaf "-4>KkncCjaf3U>6FZ:y#$vFc)(G`$62mCGjO>17TSDR,@0R5W)=QXA") (Cert.leaf "-4U>W):G;>9,@S)DRW3=[76s00I(iV66,OgG4Q0?")) (Cert.leaf "-49MO]DApB;6eHD)m`5g%QiA") (Cert.leaf "-4>KkFocCjaf3r+6u::4ojK9.;HlDMK|40=[7TSDR,@0R5FllXA")) (Cert.leaf "-4j"))))) (Cert.two (Cert.three (Cert.two (Cert.leaf "-(?") (Cert.two (Cert.three (Cert.leaf "-(>1>7,@SSDR,$N*<A_BwEEpB;6s0mx1v8:}3j") (Cert.leaf "-U$9F44(%V,$,$9MT!D^E-j6+5.;HlP=00Y91N*<(c=V5#$MW)?E-BDCV165z4?_(M#e#@040`gC(%waM67HP=U$9tD)4(Gjk66#@0%QCj") (Cert.leaf "-U$uDr+5LgCc4:4496+5#@0Dl49v,O]){X`65$,@S4Zd+,OF=)(0-Dj7O661F=0-!,.q$KF4(l3:~>#$Wmd+#@043:oVk.6z3:},eH4Cj")) (Cert.three (Cert.leaf "-(U5r+KF4(:4P`7$6s00P(U5151z040`gC119R8c)G00[$q|CG!)>#@0P40[xFDIwEa$6>HG:,KRHA_3Cj") (Cert.leaf "-(>1>7,@SSDR,$N*<A_BwEEa6L+n400Rv77HD!3iV6s0mx1v8:}3j") (Cert.two (Cert.two (Cert.leaf "-U$9F44(CU>66#@0%QCj") (Cert.leaf "-{>1xFDIwEEaR1kHGGZ(R9WQVHCj")) (Cert.leaf "-{Y9H(GM91f3:)(ApB;6eHD)mCV1xFDIwEa$6>HG:(U51#eH4D){MNa&8C(3j"))))) (Cert.two (Cert.two (Cert.leaf "-(UM+z(`eHDiC?p!YFDRKF4i0[M6W0003>5>HG4(`OW0D!X`6,g{Y9H(G(iU$,@Scd1MNa&8C(33D>1,$97FD=(0?EEa67N*<G~HCj") (Cert.three (Cert.two (Cert.leaf "-(^") (Cert.two (Cert.leaf "-(x+tD:oV5RRF4:):4:Yd200^paOsS:x6s0m%VtDVOL7W}3=jKF4(i>69R8c)cVk6f3?Ep<C?") (Cert.leaf "-(~k17T0R1s0=(R|lS)j"))) (Cert.two (Cert.leaf "-(`k$,@Sccd1gG~95f3Q4?") (Cert.leaf "-(^")) (Cert.leaf "-(MxMT!4(3ja7$,$,@0=0GIU5u49#O])`v8:0`OsSi`6L5H3%QPj"))) (Cert.leaf "-(?")) (Cert.leaf "a#")) (Cert.three (Cert.leaf "a#") (Cert.two (Cert.two (Cert.three (Cert.leaf "-=>1>HGjO]GIYLHcS`O$662?E_{Re$RF4:G~HC?pBYMT!P?5L65H}3=y#g(P4([$9N*<%Q(^") (Cert.two (Cert.leaf "-=UkMHC(:^pa9#5R8ci4h>#@0P4([$9N*<%Q(^") (Cert.leaf "-U$uD=xTI,#LL,KFPP(0-B,.[RHApa&tDQG,eH4Cj")) (Cert.leaf "-=>1>HGjOF=G[v8:}3j")) (Cert.three (Cert.leaf "-U$u`Mz(w-?Ea11>HG0X0[6gG):[>HGjOF=G[v8:}3j") (Cert.two (Cert.leaf "-=Vk#g(P4(>1v5Fl:CD[9,@S)Gv8:)?") (Cert.leaf "-U$9F44(Ap![6gG)mx1uS(0[$6,.a&8lG3j")) (Cert.two (Cert.leaf "-U$uDAp![6gG)mx1uS(0[5+55H33G3j") (Cert.leaf "-=Vk#@0P4(>1v|:CD[9,@S)Gv8:)?")))) (Cert.two (Cert.three (Cert.two (Cert.leaf "-U$uD(VOs0,eH4Cj") (Cert.two (Cert.leaf "-U$uDi>6k62m:C%wB;5#eKH(004:j6,eH4Cj") (Cert.leaf "-ZU9#5R8ci4h>#@0P4C?b"))) (Cert.leaf "-=Y,OzX(SRO7tD00y.az):(3V1>HGjOF=G[v8:}3j") (Cert.two (Cert.two (Cert.leaf "-U$9F44{0[5+|A_=jL6RF4Vq8G%Q([uS(%VK1R,tC4(-(?EaO$6,.a&8lG3j") (Cert.leaf "-ZVh>#g(P4G[dL7HDI(Cwa$6117T00:(M#$#$hPc>17TS49,@0R5Fll0`k$uD430j7.;&HG)?")) (Cert.two (Cert.leaf "-ZU9#kn(j71,KFPCC4`8>#g(P4C?b") (Cert.leaf "->1>u(D{l,g(RuZ,q#$,$62?_=)D(M.59,@S)43%Ap![#57TCCl?")))) (Cert.three (Cert.two (Cert.two (Cert.leaf "-U$9F44{ROq8G)%ApI[>HGjO]GIYLHcS(j711KRF4:)Z=)Vv#$,@0=jL65H}3=y#g(P4~$6>HG:cYNa&8Ciy,k1s0A_(?EEav8:)^") (Cert.leaf "-A_j#")) (Cert.leaf "-w")) (Cert.leaf "-U$uD(MT!d+L,KFPP(0-,#L1RHApa&tDQG,eH4Cj") (Cert.leaf "-=Y,OzX(SRO7tD00y.az):(3V1>HGjOF=G[v8:}3j")))) (Cert.two (Cert.leaf "-=YL,kn(?E_03?K9L+n43m,q1s0=`|oYKgC(0j7vH0G?pI[>HGSMW):YFDRtD}-Y69F49tD)D!=)9$K.O]3D(MF~$#O])D3?_BY656s00waz3Qj") (Cert.two (Cert.leaf "-=>1>HGSMW):YFDRtD}-Y69F49tD)D!=)9$K.O]3D(MF~$#O])D3?_BY656s00waz3Qj") (Cert.three (Cert.two (Cert.two (Cert.three (Cert.leaf "-(Y9O7T0oP?p<jL16gG):[>HGSMN;Hl4(^") (Cert.leaf "-U>KtD)(:4waM75H349#@04%A_U59v1sS0044:Y6+#@0P0^pa5OxHC?#<4(^") (Cert.two (Cert.leaf "-=0R$KN*") (Cert.leaf "-=0?"))) (Cert.leaf "-=0YH%Apa&$KF4(^")) (Cert.two (Cert.leaf "-=)9$KF4(^") (Cert.leaf "-=)j"))) (Cert.two (Cert.leaf "-M7T(Z~$M16sXm,#$9F4l(oVk2j#$,@0=)Z)>#5$,@SD)C`15+5H3C?E-B(0[$RzZCw;&#515H}G)c[>HGjk$uD40?_j#$6#kHG)Cj") (Cert.two (Cert.leaf "-=Vk6+$uD={l,@j#O5M+HG=Gl?pIY6+#@0P0xtD0I`55Fl3>$,@ScG,O$W)D^") (Cert.leaf "-=0YH%Apa&$tD^"))) (Cert.two (Cert.leaf "-=V9K,@S)i`61L+n40GC111$6s00:jtD^") (Cert.leaf "-MMrn4DCApa&,@S3%V6,O5glSZ~$M16sXm,#$u3>1F=(Dm)95111KW303?_BU9#kHG)44:M75H34(Ap![6gG)mx1uS(0[$62j#@0G3j"))))))))

theorem c19_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 176 :=
  check_sound hp hb c19 192 176 (by decide +kernel)

def c20 : Cert :=
  (Cert.leaf "p")

theorem c20_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 32 32 :=
  check_sound hp hb c20 32 32 (by decide +kernel)

def c21 : Cert :=
  (Cert.leaf "BA")

theorem c21_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 4 6 :=
  check_sound hp hb c21 4 6 (by decide +kernel)

end CollatzConjecture.TowerJumpLevelFourPart4
