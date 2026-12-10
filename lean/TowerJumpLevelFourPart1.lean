import Collatz.Community.Ledger.TowerJumpLevelFourCore

/-! Certificate pieces c8, c9, c10, c11 for the level-4 tower jump. -/

namespace CollatzConjecture.TowerJumpLevelFourPart1

open TowerJumpLevelFourCore

set_option Elab.async false

def c8 : Cert :=
  (Cert.two (Cert.leaf "!(j") (Cert.two (Cert.leaf "!(%A") (Cert.three (Cert.two (Cert.two (Cert.three (Cert.leaf "!{;r+d>n(^EEEEa&$9|Dcy6+HCP49616+gCCC=0>1,q8C?<CV771MT!w_0QM151sSCAp![,@V5H3lC^") (Cert.leaf "!(>1>7T(MT!CC?***a6r+n49,eFD)i40:V5691$W)oXS0[$6$97Ho)c=V$95FlDCjaeM5Fl=00MLgCcm(RuZ,q#$,g(=)D(RON*<(M#O])P:(R9N*<lmU9L1f3:344:M1u0vkHGPApIYFDRtD}-B,.6MHC=49K,@S)i>61OF=G::M1.a&8C=Q~H179|D)G[#@0C^") (Cert.two (Cert.two (Cert.three (Cert.leaf "!(=U9q$tDC04%V,K9$tDCDI`9#@04P19F4%V#$,OF=)=)C>$,OF=)9$tDCc}:YK5,#@X(:)G3j") (Cert.leaf "!(=xd+HC?#") (Cert.leaf "!(MM7T(wE-:`$9|DG,k5#$R8G!)(CXM+662?E_j6+HC^")) (Cert.three (Cert.leaf "!(MM7T(wE;&R8c:(%Q>,$,$67FDm:V5#$R8G!)(CXM+662?E_j6+HC^") (Cert.two (Cert.leaf "!(=^") (Cert.leaf "!(=y,K9$tDCDI`9#@04P19F4%V#$,OF=)=)C(y.aN****")) (Cert.leaf "!(=xd+HC?#"))) (Cert.leaf "!(=?"))) (Cert.three (Cert.two (Cert.two (Cert.leaf "!(Zj#") (Cert.three (Cert.two (Cert.leaf "!(ZU96+$#@0D3440[q,OF=)iXC?") (Cert.leaf "!(Z>7M61F=:mP?5K7$#@0D)=0U9669gC(w_4(RqF40D!%VtD0[$.a6KN*<C00X?")) (Cert.leaf "!(Zd+d+HC?#") (Cert.leaf "!(MM7T(wE-:V$95.@XP(Z(R9.7W3C^"))) (Cert.leaf "!(Ap")) (Cert.two (Cert.leaf "!(Ap") (Cert.two (Cert.leaf "!(Zj#") (Cert.three (Cert.leaf "!(Zx771MT!w-BwEEa67967|{0o(R565$u4cP:M7.as?pau3C^") (Cert.leaf "!(U>,$xTI(?EEaMHC=4(j751ds0IG>1gGA_lj5+9#$97T=i(?E_j#$M76s0?EaFi?") (Cert.leaf "!(Z,qkHG~k1zSP?5>R8c:C0j6,KR8c3^")))) (Cert.leaf "!(=[7L7HDI40v19F4GCwa$K5>n%V,eFD)(:(I,#L#$d200:ccj65FCV1#@0C^"))) (Cert.two (Cert.three (Cert.leaf "!{>1#@0C^") (Cert.two (Cert.two (Cert.three (Cert.leaf "!{>1,Ku(IwEEa6151>nA_)G0y/a#O])G:Yv1sS00j7,@SX?") (Cert.leaf "!{M>76FZ0U5z4(G)CV7$666t%wE_!y#egC44i>R1N*<(G)=)(y/a#OF=)GmU$96+16sXmCy6v8:3c4>L#OzXP(Ve,Os040:(I(j716KdeTC04QG[,K$9H(43C^") (Cert.leaf "!{Md+HC?#")) (Cert.leaf "!{(;>$,OF=)(GY7HD!jq$tDCX0,ON**")) (Cert.two (Cert.leaf "!{yL1>$W)(==)C?p*a,ON**") (Cert.leaf "!{%j"))) (Cert.two (Cert.two (Cert.leaf "!{%j") (Cert.leaf "!{RkHG~k1zSPjaL,@S:(PjaK6$96u:)4:)99196s0:C=jKKF4i(i911M1W0lC(-`5u4(Y5H39,$hPi4%V#O1WS!)9$M+HG=c(?pa&6>O6Fw-}0:jK,#LHlj#b")) (Cert.leaf "!{U51,@S!)Dx+7,@SS49,$N*<A_By#O$N*<4(4=jL#$9|D!)(md+61F=0YH%A_{j7116v8:Q=,K$,@Sl,@j#b"))) (Cert.leaf "!{j"))) (Cert.two (Cert.two (Cert.leaf "!{j") (Cert.three (Cert.two (Cert.two (Cert.leaf "!(MT!=V9K,$W?E-)DC?b") (Cert.leaf "!(MT!=jLReTD!49,O5$62m4=C=~$#58:d1$d200=)=)>q,@S}C1765H)X?")) (Cert.leaf "!(Mn;>eFDD44:j6L7qW3(SReTD!4`d1$d200=)=)yv1gG(0j765H)X?")) (Cert.two (Cert.leaf "!(MFD!([911s0G!j#58:4(%V,$v>z(4m(3?K$qLgCc)S0[>N*<c=0>1/a&FPcj67|{(?") (Cert.two (Cert.leaf "!(MFD!([911s0G!j#58:4(C?b") (Cert.leaf "!(MFD!([911s0G!j#58:4(C>OktD:C=,K1d1F=)XG,$9F4C(U967HP(%ApB;x1W0l:(x+vFcXD!,qFPV7knG!0G,e11s0^_j6+,.@03i?"))) (Cert.leaf "!{>16+u(=)?EB;x1N*<(l:(R562mP:x1,$MT!(0?Ea$R,@S):d20X?"))) (Cert.two (Cert.leaf "!(Mn;>eTD440j5+7qW3(SC11L9F4DC(VO1egCD)cU$96eHD):4>v5Fl:=)(y8U$#@0D31M$uDZjq7#Os04%A_wa11.62X?p!;>HG{DRM557T44(wa1.LHl0-!U55$9W33Q?") (Cert.leaf "!(=;>91,@S!:44`#Oq$,@SCX(4`dOz0C04>v5,g{4(0:,K1#5$uPC%V6q8G}mY6W0X?"))) (Cert.leaf "a#"))))

theorem c8_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 188 :=
  check_sound hp hb c8 192 188 (by decide +kernel)

def c9 : Cert :=
  (Cert.two (Cert.leaf "I%j") (Cert.two (Cert.leaf "I4A") (Cert.three (Cert.two (Cert.two (Cert.leaf "IDj") (Cert.three (Cert.leaf "IDML>7T(4P?$#k1s0A_(3?KH1>HG0?") (Cert.two (Cert.leaf "IDU$91W0co;>eW}00j7Wj#b") (Cert.two (Cert.leaf "IDynM71sS!V9WQX?") (Cert.leaf "ID%j"))) (Cert.leaf "IDr+9tD)Dy.OF=3D!)4>K6N***<=0YH%Ap![](iV66v8:Q0?"))) (Cert.two (Cert.three (Cert.leaf "I%r+1>HGS44(j7$9.as?_B4D[9WQ4(j7k67W}P(~$df3XCA") (Cert.leaf "I~9knc(Rk6W00:DMvH0GwE-jq56r+n4D)?EEa&55Fl3A") (Cert.two (Cert.two (Cert.leaf "Ior+ON*<(oxv8:03G!Y67T:0R$6z:C?_!U555H33?") (Cert.three (Cert.leaf "IoxvH?b") (Cert.leaf "Ior+ON*<(oxv8:03G!Y67T:SU96.5H0:)l?") (Cert.leaf "!;>HG(GU5M5H3^_BC?"))) (Cert.leaf "Io?"))) (Cert.three (Cert.two (Cert.two (Cert.leaf "ID!j#") (Cert.three (Cert.leaf "ID!M>ON*<(oxv8:03G!Y67T:SU96.5H0:)l?") (Cert.leaf "!;>HG(GU9v8:04:x$,@SGI,.a1MN*<^E_BC?") (Cert.leaf "ID!d+vH?b"))) (Cert.leaf "I%Ap")) (Cert.leaf "Io;>eTD4`q$,$62?_(C0x9WQ000[$tD=SRO5FC:?_BYL$#O])D):0M.aW:)l?") (Cert.leaf "Io;>eTD4`q$,$6FA_(C0x9WQVHG0?")))) (Cert.two (Cert.two (Cert.leaf "Io;>eTDy2jq9H(C0U9WQ000;>HG{ROf3:?_Y67T:SRO9WQ43?") (Cert.three (Cert.leaf "I~k7FD(P0YL#$WmG0?pIY.@Xo,tCy6>HG::,KH=):Yd+T-P?5KLgCc){MnYvzC(S%V,@Sj776,#$W:CG(>1F=(`eHD(j77dv8:)c3:Y67T:SRO9WQ43?") (Cert.leaf "I~k7T(PV159W3QD?") (Cert.leaf "I~k7T(PV159F44G(Mq6t%A_}C0Y.gio,tCD(Y$M5g%Q^E-%ApI[1s0GI[1,$Na20mc49KRH(IC=x6v5H3S)=0RHApIYd+T-P?5KLHc){M/ahP0A_Y67T:SRO9N*<l43?"))) (Cert.two (Cert.leaf "IDj") (Cert.leaf "IDr+$9u=^EEEEpa617T0m>767T:SRO9WQ43?"))) (Cert.leaf "a#"))))

theorem c9_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 8 :=
  check_sound hp hb c9 192 8 (by decide +kernel)

def c10 : Cert :=
  (Cert.leaf "b")

theorem c10_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 72 :=
  check_sound hp hb c10 192 72 (by decide +kernel)

def c11 : Cert :=
  (Cert.two (Cert.leaf "I%j") (Cert.two (Cert.three (Cert.two (Cert.two (Cert.leaf "Io;>eW}00j7T?") (Cert.three (Cert.leaf "I~>Mz(wEEEEI[7K,@S)(0SM.a167T?_):(Rk62m:cj6$9KH(04U$65H)Xo4U>F`5OW0DoXU$,$67HPX0r+HG(`Of3:j#@0GGY1gGZV9WQ0?") (Cert.leaf "I~$xTIcY2j#eT)o`561>nZ}3([s0,kHG)=,tC1e9u=PD0R196eTc)>FoDj7O#55Fl:}G~H%VRMv8:X:):V511W0A_%ApB;,.;H%Q(?") (Cert.leaf "I~>M1F=(wEEEp![vO]PZ0Rk62m:cj6$9KH(04U$65glXo>7T(P>$,g{cd16657T4?E_BG>1s0,kHG)=Cja5O#O])CD>1tD!0y,#5+HG!CC16$,O]){-,.;8U$#@0D330Y1sS!V9WQ0?"))) (Cert.two (Cert.leaf "IDj") (Cert.leaf "ID>71sS!V9WQ0?"))) (Cert.two (Cert.two (Cert.three (Cert.leaf "IDM>19F4G(y.a&62m3(i4V#$9.a20:40`95H3(0m>171KHiX(-!,.q8l?") (Cert.leaf "IDx+1>FowEEpa&7L7T(G!:}j56df3X(?") (Cert.leaf "I~5+L+nPm`9#$#@0c4GvOsSG0Y55H33D?")) (Cert.leaf "IDj")) (Cert.two (Cert.leaf "Io;>eFDD4`L1N*<(CV1R|l00mY662?E_0-YR8cSRO$6s00?pa&8l?") (Cert.three (Cert.leaf "ID;r+,#@X(i(yFo%V,eT)(j7$d7$62mG)S)`6d1s0~HCo0RgCZY66Fw_0-YR8cSRO$6s00?pa&8l?") (Cert.leaf "I~k1>HGSMW)?_BGId+1s0,Os0PD>1KW3X(?") (Cert.leaf "I~5+L+nP?<30M755H33D?")))) (Cert.two (Cert.two (Cert.three (Cert.leaf "I%r+7T(44(j79#5M|=S)49F`5f3QPA") (Cert.leaf "I~9|D?") (Cert.leaf "Iy6+>n4=)A_j#$MdO]C0C?*ato(j7L+9WQXCA")) (Cert.leaf "I%r+7T(44(Rx6f3?E_4D[9WQ4(>775FliXV,qH=(3?b")) (Cert.two (Cert.three (Cert.leaf "I~9|D?") (Cert.leaf "Iy6+>n4=)wpa&11d62?_Xwat~>Fo49,eT)iC>HGUk#5R8ciC`1gG=)cYq15FC:)c3ja5r9WQXCA") (Cert.leaf "I%r+7T(MT!G)9#5M|=S)4C1595f3QPA")) (Cert.leaf "IDj")))) (Cert.leaf "I4A")))

theorem c11_ok {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P) :
    Descent P 192 136 :=
  check_sound hp hb c11 192 136 (by decide +kernel)

end CollatzConjecture.TowerJumpLevelFourPart1
