import Collatz.Community.Ledger.DeepTowerJumpTwo

/-!
# The level-4 tower jump is the Collatz conjecture

Same method as `TowerJumpLevelThree`, at level 4: the binary comparison
`P (2^4 u - 1) → P (2^(4+1) u - 1)` with shortcut invariance and `P 1` gives `P n` for all
positive `n`. The certificate is a split tree whose leaves carry move words. To keep the source
short the words are stored compressed by a fixed substitution table, `expand` restores them, and
`check` replays every leaf. One kernel evaluation per top-level piece of the tree checks it.
-/

namespace CollatzConjecture.TowerJumpLevel4

open TowerJumpIsCollatz

private abbrev F (P : ℕ → Prop) (x : ℕ) := P (x - 1)

/-- The level-4 binary comparison. -/
def Binary (P : ℕ → Prop) : Prop := ∀ u : ℕ, 0 < u → P (16*u-1) → P (32*u-1)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P)

include hp

private theorem oddEdge {x y : ℕ} (eqn : x+1 = 2*y) : F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_even _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

private theorem evenEdge {x y : ℕ} (hx : 0 < x) (eqn : 3*x = 2*y) :
    F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_odd _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

private theorem freeJump {x : ℕ} (hx : x % 4 = 3) : F P x ↔ F P (3*x) := by
  let q := x/4
  have ex : x = 4*q+3 := by dsimp [q]; omega
  exact (oddEdge hp (y:=2*q+2) (by omega)).trans
    ((evenEdge hp (y:=3*q+3) (by omega) (by omega)).trans
    (((oddEdge hp (x:=6*q+5) (by omega)).symm).trans
    (oddEdge hp (x:=3*x) (by omega)).symm))

omit hp in
private def Descent (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ t : ℕ, ∃ y, 2 ≤ y ∧ y < a*t+b ∧ (F P y → F P (a*t+b))

omit hp in
private theorem splitTwo {a b : ℕ} (h0 : Descent P (2*a) b)
    (h1 : Descent P (2*a) (b+a)) : Descent P a b := by
  intro t
  rcases Nat.mod_two_eq_zero_or_one t with e | o
  · have et : t = 2*(t/2) := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/2)
  · have et : t = 2*(t/2)+1 := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/2)

omit hp in
private theorem splitThree {a b : ℕ} (h0 : Descent P (3*a) b)
    (h1 : Descent P (3*a) (b+a)) (h2 : Descent P (3*a) (b+2*a)) : Descent P a b := by
  intro t
  have rem : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases rem with r | r | r
  · have et : t = 3*(t/3) := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/3)
  · have et : t = 3*(t/3)+1 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/3)
  · have et : t = 3*(t/3)+2 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+2*a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h2 (t/3)

private abbrev Aff := ℕ × ℕ

private def atIndex (p : Aff) (t : ℕ) := p.1*t + p.2

private def aligns (L : ℕ) (x : Aff) (s R : ℕ) (y : Aff) : Bool :=
  decide (L*x.1 = R*y.1 ∧ L*x.2+s = R*y.2)

omit hp in
private theorem aligns_sound {L s R : ℕ} {x y : Aff} (h : aligns L x s R y = true) (t : ℕ) :
    L*atIndex x t+s = R*atIndex y t := by
  obtain ⟨h1,h2⟩ := of_decide_eq_true h
  unfold atIndex
  calc L*(x.1*t+x.2)+s = (L*x.1)*t+(L*x.2+s) := by ring
       _ = R*(y.1*t+y.2) := by rw [h1,h2]; ring

private def residue (p : Aff) (m r : ℕ) : Bool := decide (p.1 % m = 0 ∧ p.2 % m = r)

omit hp in
private theorem residue_sound {p : Aff} {m r : ℕ} (h : residue p m r = true) (t : ℕ) :
    atIndex p t % m = r := by
  obtain ⟨h0,hr⟩ := of_decide_eq_true h
  unfold atIndex
  rw [Nat.add_mod, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, hr]

private inductive Move where
  | halfOdd | invHalfOdd | toThree | toTwo | freeUp | freeDown | binaryDown

private def parseMove : Char → Option Move
  | 'A' => some .halfOdd
  | 'a' => some .invHalfOdd
  | 'B' => some .toThree
  | 'b' => some .toTwo
  | 'J' => some .freeUp
  | 'j' => some .freeDown
  | 'p' => some .binaryDown
  | _ => none

private def next (m : Move) (x : Aff) : Aff :=
  match m with
  | .halfOdd => (x.1/2, (x.2+1)/2)
  | .invHalfOdd => (2*x.1, 2*x.2-1)
  | .toThree => (3*x.1/2, 3*x.2/2)
  | .toTwo => (2*x.1/3, 2*x.2/3)
  | .freeUp => (3*x.1,3*x.2)
  | .freeDown => (x.1/3,x.2/3)
  | .binaryDown => (x.1/2,x.2/2)

private def permitted (m : Move) (x y : Aff) : Bool :=
  match m with
  | .halfOdd => aligns 1 x 1 2 y
  | .invHalfOdd => aligns 1 y 1 2 x
  | .toThree => decide (0 < x.2) && aligns 3 x 0 2 y
  | .toTwo => decide (0 < y.2) && aligns 3 y 0 2 x
  | .freeUp => residue x 4 3 && aligns 3 x 0 1 y
  | .freeDown => residue y 4 3 && aligns 3 y 0 1 x
  | .binaryDown =>
    let u : Aff := (x.1/32,x.2/32)
    decide (0 < u.2) && aligns 32 u 0 1 x && aligns 16 u 0 1 y

include hb in
private theorem permitted_sound {x y : Aff} (m : Move)
    (hm : permitted m x y = true) (t : ℕ) :
    F P (atIndex y t) → F P (atIndex x t) := by
  have pos (p : Aff) (h0 : 0 < p.2) : 0 < atIndex p t := by unfold atIndex; omega
  cases m with
  | halfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mpr
  | invHalfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mp
  | toThree =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos x (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mpr
  | toTwo =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos y (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mp
  | freeUp =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex x t = atIndex y t := by simpa using aligns_sound e t
    rw [← eqv]
    exact (freeJump hp (residue_sound p t)).mpr
  | freeDown =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex y t = atIndex x t := by simpa using aligns_sound e t
    rw [← eqv]
    exact (freeJump hp (residue_sound p t)).mp
  | binaryDown =>
    let u : Aff := (x.1/32,x.2/32)
    obtain ⟨ab,eH⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨positive,eK⟩ := Bool.and_eq_true_iff.mp ab
    have eqK : 32*atIndex u t = atIndex x t := by simpa using aligns_sound eK t
    have eqH : 16*atIndex u t = atIndex y t := by simpa using aligns_sound eH t
    rw [← eqK, ← eqH]
    exact hb (atIndex u t) (pos u (of_decide_eq_true positive))

private def replay (x : Aff) : List Char → Option Aff
  | [] => some x
  | c :: w => do
    let m ← parseMove c
    let y := next m x
    if permitted m x y then replay y w else none

include hb in
private theorem replay_sound (w : List Char) (x z : Aff)
    (hw : replay x w = some z) (t : ℕ) : F P (atIndex z t) → F P (atIndex x t) := by
  induction w generalizing x with
  | nil =>
    have e : x = z := Option.some.inj hw
    rw [e]; exact id
  | cons c w ih =>
    cases e : parseMove c with
    | none => simp [replay, e] at hw
    | some m =>
      by_cases ok : permitted m x (next m x) = true
      · have hx : replay (next m x) w = some z := by simpa [replay,e,ok] using hw
        exact fun hz => permitted_sound hp hb m ok t (ih _ hx hz)
      · simp [replay,e,ok] at hw

private def validLeaf (x : Aff) (word : List Char) : Bool :=
  match replay x word with
  | some y => decide (0 < x.2 ∧ 2 ≤ y.2 ∧ y.1 ≤ x.1 ∧ y.2 < x.2)
  | none => false

include hb in
private theorem validLeaf_sound (a b : ℕ) (w : List Char)
    (v : validLeaf (a,b) w = true) : Descent P a b := by
  cases e : replay (a,b) w with
  | none => simp [validLeaf,e] at v
  | some z =>
    have ⟨_,lo,sl,base⟩ : 0 < b ∧ 2 ≤ z.2 ∧ z.1 ≤ a ∧ z.2 < b := by simpa [validLeaf,e] using v
    intro t
    refine ⟨atIndex z t, ?_, ?_, replay_sound hp hb _ _ _ e t⟩
    · unfold atIndex; omega
    · unfold atIndex; exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t sl) base

private def rule : Char → Option String
  | '!' => "BB"
  | '#' => "bb"
  | '$' => "ba"
  | '%' => "AB"
  | '&' => "J$"
  | '(' => "A!"
  | ')' => "j%"
  | '*' => "bp"
  | '+' => "&&"
  | ',' => "J#"
  | '-' => "!!"
  | '.' => "##"
  | '/' => ".*"
  | '0' => "j("
  | '1' => ",a"
  | '2' => "/-"
  | '3' => "))"
  | '4' => "%%"
  | '5' => "$$"
  | '6' => "#a"
  | '7' => "$&"
  | '8' => "2)"
  | '9' => "1&"
  | ':' => "0B"
  | ';' => "a+"
  | '<' => "*-"
  | '=' => "(B"
  | '>' => "+&"
  | '?' => "jA"
  | '@' => "$2"
  | 'C' => "%)"
  | 'D' => "%("
  | 'E' => "pp"
  | 'F' => "/<"
  | 'G' => "%0"
  | 'H' => "@3"
  | 'I' => "!B"
  | 'K' => "6&"
  | 'L' => "$+"
  | 'M' => "1+"
  | 'N' => "/*"
  | 'O' => "$1"
  | 'P' => "4)"
  | 'Q' => "3)"
  | 'R' => ",7"
  | 'S' => "0("
  | 'T' => "8("
  | 'U' => "%;"
  | 'V' => "A+"
  | 'W' => "N<"
  | 'X' => "0)"
  | 'Y' => ";7"
  | 'Z' => "(!"
  | '[' => ";1"
  | ']' => "2:"
  | '^' => "%?"
  | '_' => "p-"
  | '`' => "%9"
  | 'c' => "%:"
  | 'd' => ",6"
  | 'e' => "5&"
  | 'f' => "52"
  | 'g' => "$F"
  | 'h' => "98"
  | 'i' => "()"
  | 'k' => "$>"
  | 'l' => "%3"
  | 'm' => "0!"
  | 'n' => "8="
  | 'o' => "%="
  | 'q' => "#7"
  | 'r' => "++"
  | 's' => "$8"
  | 't' => "K8"
  | 'u' => "h4"
  | 'v' => ",5"
  | 'w' => "AE"
  | 'x' => ",L"
  | 'y' => "%>"
  | 'z' => "1]"
  | '{' => "(("
  | '|' => "fQ"
  | '}' => ")0"
  | '~' => "4;"
  | _ => none

private def expandC : ℕ → Char → List Char
  | 0, c => [c]
  | n+1, c => match rule c with
    | some s => s.toList.flatMap (expandC n)
    | none => [c]

private def expand (s : String) : List Char := s.toList.flatMap (expandC 200)

private inductive Cert where
  | leaf (w : String)
  | two (l r : Cert)
  | three (l m r : Cert)

private def check : Cert → ℕ → ℕ → Bool
  | .leaf w, a, b => validLeaf (a,b) (expand w)
  | .two l r, a, b => check l (2*a) b && check r (2*a) (b+a)
  | .three l m r, a, b => check l (3*a) b && check m (3*a) (b+a) && check r (3*a) (b+2*a)

include hb in
private theorem check_sound (c : Cert) (a b : ℕ) (h : check c a b = true) : Descent P a b := by
  induction c generalizing a b with
  | leaf w => exact validLeaf_sound hp hb a b _ h
  | two l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    exact splitTwo (ihl _ _ h.1) (ihr _ _ h.2)
  | three l m r ihl ihm ihr =>
    simp only [check, Bool.and_eq_true] at h
    exact splitThree (ihl _ _ h.1.1) (ihm _ _ h.1.2) (ihr _ _ h.2)


private def c0 : Cert :=
  (Cert.leaf "A")

private def c1 : Cert :=
  (Cert.leaf "!j")

private def c2 : Cert :=
  (Cert.leaf "!%A")

private def c3 : Cert :=
  (Cert.two (Cert.two (Cert.leaf "!Ap") (Cert.three (Cert.two (Cert.leaf "!Z?") (Cert.two (Cert.leaf "!ZU96+HC44VL>gCG(^paO>17TSDR,@0R|lXPj") (Cert.three (Cert.two (Cert.leaf "!Z`9F4D[9N**<)=)~>n4`q61W0=X(`OL5H3l0o?") (Cert.leaf "!Z^")) (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Z`9F4D[9N*<l4U>n,K,O])(3DR6W00o?")) (Cert.leaf "!ZML+17TS49,@S)D!,qFP:jqeHD(MFD!U551OsS)(yW):d>HG)S(y6+1dF(Xl(i911KW3X?")))) (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!Z`9F4D[9WQ4U>n4`q6z:}49,$9tD)C(j7L1W0C0cxe7HD!)U95W)=)i0I>11v8:)?E![N*<(%Q?") (Cert.leaf "!Z^")) (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Z`9F4D[9WQ`H(o?")) (Cert.leaf "!=[7TS%V,@0R|^")) (Cert.leaf "!ZUkKF4(:^p!Y5g%Q4(>1v,@S(mjL1,O])Z0C`7116d2003?***<4D[9F4G(U9665H}0G3j")) (Cert.leaf "!Z?")) (Cert.two (Cert.leaf "!Z?") (Cert.two (Cert.three (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Z`9N*<^")) (Cert.two (Cert.leaf "!Z`9W)?") (Cert.leaf "!Z^")) (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Z`9W)?"))) (Cert.three (Cert.two (Cert.leaf "!Z(Y9O17T00oP?5L1sSICV1#k|ZG!j#$96s0:G(R9eN*<GXPj") (Cert.leaf "!ZUktD:^p!Y5g%Q4(R#OMT!Z^E-j#$#e$,@SG)9W)?")) (Cert.leaf "!ZUktD:^p!Y5g%Q4(>1,$9$tDCCZjL1,OF=)Z0Cy66,OF=)9$tDCC?.p***<^") (Cert.leaf "!ZUktD:^p!Y5g%Q9,@S)49W)?")))))) (Cert.two (Cert.leaf "!=?") (Cert.three (Cert.two (Cert.two (Cert.three (Cert.leaf "!=>11>FoZj6+RH(I(CC?#**aR|^") (Cert.two (Cert.leaf "!=(?") (Cert.two (Cert.leaf "!=(Uk6eTc:^pa9q5FlCD(>1#Os04(3j") (Cert.three (Cert.leaf "!=(>71,Os0PXCj") (Cert.leaf "!=(x+K|40Pj") (Cert.leaf "!Ukn^_)9$911f3:(IGA_jL1$.#$uQD=)99995H3(0:0Cy6R$97T=c3%Ap![.61s0~H^paz)?")))) (Cert.leaf "!=>11>nZj6+RgC(I(CC?#**aMdrn%A_0l(YgC`1#$KgCi(S!d+.a20:(%ApB;.a9R8c)C:(R5O7T04`q|CD(MF`u=(4Vd95H3(3V7MHC(S=jK11,$MT!(00mjqvxHC?#<0m[162?E-{(j711,eH4C0-!d+765H}33?")) (Cert.three (Cert.leaf "!=(;L+FoP?5L>gCG(GU9v8:0`OsSiU$,@0M#@0P?p;#@04Q~5+kn^E-30j6>76+HC4VFD-B,.KtD33Cj") (Cert.leaf "!=(;L+N**<)GPj") (Cert.leaf "!Ukn^_)U$,K9|D:)UHGU$951z04=G[v65FC?p<D)DR.a&gC=0C?b"))) (Cert.two (Cert.leaf "!=ydrn%A_0U51#$d200:0^EpB;5,kn(:C0j6>1167H43%Q=>7/IYFD(40?Ea6qF403A") (Cert.leaf "!=%j"))) (Cert.two (Cert.two (Cert.leaf "!=%j") (Cert.leaf "!=`58?")) (Cert.two (Cert.leaf "!=U>,O])(:4M+1$,$W?EE-ii91u0=>7dd2000:Q,k$tDc(:,K7FDRtD)m%VL,OKHi:=C11e,q8C:Zcd15tDo~$#5gCS)=,KR$tDC:3yR9H(C:V5H)js?") (Cert.leaf "!=(;L+W):G(ML1q8G)C0Cja5s?"))) (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!=Mz(Z,qeHD(~$q11s0G!=}[,$d7FD}mwa7R8c03?#") (Cert.two (Cert.leaf "!==drKkncC?E<(j71695g%QiD![16>#@0P^_jq8G3j") (Cert.leaf "!==j#"))) (Cert.leaf "!=Ukv8:X49F4G[qknc)>n(3ja7.a20:(U$97qF40G!)DRdz}~$,.a1z030cYT(M2jL1tD!0G(0j76kNa20:}ApIY,K|cl3j") (Cert.two (Cert.leaf "!==YMeFDDw_0M#$62?_P?5K5FlPj") (Cert.two (Cert.leaf "!==j#") (Cert.leaf "!=M1F=(Z,qeHD(MFD!Cja511v8:):YL7T(G!04Cja#511KW3X?")))) (Cert.three (Cert.two (Cert.leaf "!=(RM+1s0A_Di911,#@X=0-,.7H=~$#58:G(VO9N*<lPj") (Cert.leaf "!=(?")) (Cert.two (Cert.leaf "!=(?") (Cert.leaf "!=(x+KkncCjaf3=~$#58:G(VO9N**<)=)Cj")) (Cert.leaf "!=Ukv8:X4(RL19F4G(c)V,$,kgCG)=0j719.a20:PZd+6>HG:0-,.7H(;>gCG(GU9v8:0`OsSiU$,@S%V,$.a162?E-^_I`555Fl33`6r+n4D)=jKHiV699N*<l:)Cj"))) (Cert.two (Cert.leaf "!=%j") (Cert.three (Cert.leaf "!=%M+KkncCjaf3=DRK,$toXiVM6,$hP(I(R5f3QG)=>7/IYT(40?Ea6q8G3A") (Cert.two (Cert.leaf "!=`$9u=c(Y$62mG(>1.a1.a&H=:03>9F4`qF404Z):[15gl0=xTIGj5O.a762mXmjL>gCG(G`9OsSi=x,$.a162?E-^_I`555Fl33o>7T(~$dRN*<C=?pIY,K|cl3A") (Cert.leaf "!=`$9u=cd>9H(c(C11695H3io>7/IYT(40?Ea6q8G3A")) (Cert.leaf "!=`9tD)o>7/IYT(40?Ea6q8G3A")))))))

private def c4 : Cert :=
  (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!=U5>Fo%V,eT)(:,K7|i4u0[>117T0SDR,@S)?pa7L5H3CXCj") (Cert.two (Cert.leaf "!=%j") (Cert.three (Cert.leaf "!=yMz(wEEaKM>HG(w-jqL9WQX0PA") (Cert.two (Cert.leaf "!=~5+1kFoCw_3ja5$61>FoZ}3jaL7T(~$dRF4Vq8Glwa7|(%j") (Cert.leaf "!=yMz(wEEpa&L+FoP?5#eT)D[ktD:C(-B,.K1d1F=)XG,$9WQ(%j")) (Cert.leaf "!=y6+|=)CA")))) (Cert.leaf "a#") (Cert.two (Cert.leaf "!=U5>n%V,eFD)(:(M#$d200:G!YR7TZP?5K1$N**<304%VMz(w_[1FU55H33lPj") (Cert.two (Cert.three (Cert.leaf "!=yMz(w_[1/tllPA") (Cert.leaf "!=yL7HDIM1zSA_j#O669H(w-IGj5O6v8:QPA") (Cert.leaf "!=`Lr7T(44cj6.$tocU$961s0C(4U$65H)VHGPA")) (Cert.leaf "!=%j")))) (Cert.leaf "!=?")) (Cert.two (Cert.leaf "!Ap") (Cert.three (Cert.two (Cert.two (Cert.leaf "!ZU>,eT)(:,K7|i4%V#eT)Pj") (Cert.three (Cert.leaf "!Zd+T->765u4:j620-YR8cSRO$6s00?pa&8%Q?") (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!Zy#eT)P>$6M+nDPC?#pa&1d20X^")) (Cert.two (Cert.leaf "!Zy#eFD)P19,kn(mm,q9RF4:)`,$d200?_Dy2jq8GZV9F4`qF40yq8GCPV>gC%V6OgGim?pa&1d20X^") (Cert.leaf "!Z^")))) (Cert.leaf "!Z?")) (Cert.leaf "a#") (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!Z^") (Cert.leaf "!ZyL>HG(^Epa,e9|D)P19MHCi^")) (Cert.two (Cert.two (Cert.leaf "!Z`u=,KL7HDI%Apa&O6v8:Q4ij") (Cert.leaf "!Z`u=,KL7HDI%Apa&O6v8:Q4i91>L|A_:w-V5eHD4U$R8cd91s0=30~$#5+|w-Dj7O6sX:j6#b")) (Cert.leaf "!Z^")) (Cert.leaf "!Zr+eHDZ)`KR8c)i>61KW303(-!d+76s0?Ea2X?")) (Cert.leaf "!ZU>,eFD)(:y#$d200:Gvrn4mj#k155F%Q:G)(MK,@S)(md+61O]G:0-,#L1.a&8C=33VL>HG(^pak9WQXPj")) (Cert.leaf "!Z?")))))

private def c5 : Cert :=
  (Cert.leaf "b")

private def c6 : Cert :=
  (Cert.leaf "b")

private def c7 : Cert :=
  (Cert.two (Cert.two (Cert.leaf "!(%A") (Cert.three (Cert.two (Cert.two (Cert.leaf "!{j") (Cert.three (Cert.leaf "!{ML7FD(GI,.a1L|=[7TS(G)V#5$9F44C`1O]G=`|Dx+15W)A_3(j7,kgCG)(S[eTG,OK1s0=mCja517W}C^") (Cert.two (Cert.leaf "!(x+no)V,k6W00:0X?") (Cert.leaf "!{>16+kn^_)C?E*B;6k7T(4X:j6,$q8G:YKH(00-x11q8G)wB;9WQ0S(?")) (Cert.leaf "!{R9L+n43m,q1s0=`|D!,q6rnD03>9R8cj6MHCA_~95tDPD(j711$/B;HC?#<3i?"))) (Cert.two (Cert.three (Cert.two (Cert.leaf "!(=,K9L+n43j7ku(P0jKk62m:c40j$v8:j658?") (Cert.leaf "!(=?")) (Cert.leaf "!(UkL>Fo4c0ljO161F=?_0>1deTCX>,qFP:i(R6,O])A_}Ix176v8:3C=`$9$tDC4=xtD0I`55Fl3y6197FD=Z3?EpO$N***<^") (Cert.leaf "!(x+no)>6+K|40=311>u(Dyn(j71#5HS!Vu(y2j#Odf3X(Z?pIY#eT)`61W0=0Dy2j6+#LHC?#p<A_ZjL1MFD!wEa$6L5H3%QZU551>nA_}j5u49#O])4Dy895,$hP(PC>5v1sS0:C0d9xHC?#<)?")) (Cert.three (Cert.two (Cert.leaf "!(=[7xTI40v1u0CUeFDRKW3:)G:YKH(0VeTD{RO$d200=0>1N*<(C:[1q8G)wB;9WQ0S~>#$9z=iwEpa&,#LHlS?") (Cert.leaf "!(Ap")) (Cert.leaf "!(=Y,kHG)(SRO7FD0D!x1,@0R|lC^") (Cert.leaf "!(=Y,kgCG)(SRO7W}C^")))) (Cert.two (Cert.two (Cert.leaf "!(>z(`eHD(3?b") (Cert.three (Cert.two (Cert.leaf "!(=?") (Cert.leaf "!(>1F=(`eHD(31M7L7T(G!0C0j6111KW3X?")) (Cert.two (Cert.leaf "!(=,KLrn4P0V5#58:cV$91tD!:^pa9d2004(R6+#O])P0`5W)=)ZY62mVu(C~$K,.a&W3c(-I,.6+1d20X%Q?") (Cert.leaf "!(=?")) (Cert.two (Cert.leaf "!(=?") (Cert.two (Cert.leaf "!(=U5>n,K,O])(34`/a20S%j") (Cert.three (Cert.leaf "!(U>,@S:4=jL,K.a9H{iiC1$KF4(=x895FlD!Y62mS%V,$.a11F=X?pa7MHC(X?") (Cert.leaf "!Uf3j") (Cert.leaf "!(=M1L7HDIApa&16v8:QC^")))))) (Cert.two (Cert.leaf "!{j") (Cert.three (Cert.two (Cert.two (Cert.leaf "!{U96FZjL1MT!wE_):YFD(M/a1s0oV56s0S:49K,@V5H3lS(U>,$#eT)GIM76W003?.p") (Cert.leaf "!{RLrn4PSR5#58:c3?b")) (Cert.two (Cert.leaf "!{`O>nApa&1,tCCGoxK$MHC(C1z0X?") (Cert.leaf "!{%j"))) (Cert.two (Cert.leaf "!{>1L7HDIwEEp!Y7,K|clV95>nG0?E-%VK2j#$hPDU9R8c)D`O.af303i?") (Cert.leaf "!{U96W0S(Md+HC?#b")) (Cert.leaf "!(>1F=(`eHDiV>1,tCCCV7L7T(G!0ljO11KW3X?")))) (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "!{U962m)DRd1zX0o[117,@S000SRO15FC:Z0U512j#O])cU9,q8C:49tD)%Q?") (Cert.two (Cert.leaf "!{%j") (Cert.leaf "!{yM17tD0SwEEa,O])=>7,q7Hoo=jK1,KFPC^pI[11v8:)?_V9,q8C:49tD)%Q?"))) (Cert.leaf "!{r+5$MT!G)wEEEB;$97$62mG=^pa5H)md+KH(X?") (Cert.leaf "!{r+$9,@S)49WQC^")) (Cert.leaf "!{j")) (Cert.leaf "!{Y$M>n4Z)CjaL.a20:(3ja789|%ApIYq8GGIY699H(CcjLOsSZ=jK16f3?<Vu{(ROgG{M.a&W34Q?")))) (Cert.leaf "!(j"))

private def c8 : Cert :=
  (Cert.two (Cert.leaf "!(j") (Cert.two (Cert.leaf "!(%A") (Cert.three (Cert.two (Cert.two (Cert.three (Cert.leaf "!{;r+d>n(^EEEEa&$9|Dcy6+HCP49616+gCCC=0>1,q8C?<CV771MT!w_0QM151sSCAp![,@V5H3lC^") (Cert.leaf "!(>1>7T(MT!CC?***a6r+n49,eFD)i40:V5691$W)oXS0[$6$97Ho)c=V$95FlDCjaeM5Fl=00MLgCcm(RuZ,q#$,g(=)D(RON*<(M#O])P:(R9N*<lmU9L1f3:344:M1u0vkHGPApIYFDRtD}-B,.6MHC=49K,@S)i>61OF=G::M1.a&8C=Q~H179|D)G[#@0C^") (Cert.two (Cert.two (Cert.three (Cert.leaf "!(=U9q$tDC04%V,K9$tDCDI`9#@04P19F4%V#$,OF=)=)C>$,OF=)9$tDCc}:YK5,#@X(:)G3j") (Cert.leaf "!(=xd+HC?#") (Cert.leaf "!(MM7T(wE-:`$9|DG,k5#$R8G!)(CXM+662?E_j6+HC^")) (Cert.three (Cert.leaf "!(MM7T(wE;&R8c:(%Q>,$,$67FDm:V5#$R8G!)(CXM+662?E_j6+HC^") (Cert.two (Cert.leaf "!(=^") (Cert.leaf "!(=y,K9$tDCDI`9#@04P19F4%V#$,OF=)=)C(y.aN****")) (Cert.leaf "!(=xd+HC?#"))) (Cert.leaf "!(=?"))) (Cert.three (Cert.two (Cert.two (Cert.leaf "!(Zj#") (Cert.three (Cert.two (Cert.leaf "!(ZU96+$#@0D3440[q,OF=)iXC?") (Cert.leaf "!(Z>7M61F=:mP?5K7$#@0D)=0U9669gC(w_4(RqF40D!%VtD0[$.a6KN*<C00X?")) (Cert.leaf "!(Zd+d+HC?#") (Cert.leaf "!(MM7T(wE-:V$95.@XP(Z(R9.7W3C^"))) (Cert.leaf "!(Ap")) (Cert.two (Cert.leaf "!(Ap") (Cert.two (Cert.leaf "!(Zj#") (Cert.three (Cert.leaf "!(Zx771MT!w-BwEEa67967|{0o(R565$u4cP:M7.as?pau3C^") (Cert.leaf "!(U>,$xTI(?EEaMHC=4(j751ds0IG>1gGA_lj5+9#$97T=i(?E_j#$M76s0?EaFi?") (Cert.leaf "!(Z,qkHG~k1zSP?5>R8c:C0j6,KR8c3^")))) (Cert.leaf "!(=[7L7HDI40v19F4GCwa$K5>n%V,eFD)(:(I,#L#$d200:ccj65FCV1#@0C^"))) (Cert.two (Cert.three (Cert.leaf "!{>1#@0C^") (Cert.two (Cert.two (Cert.three (Cert.leaf "!{>1,Ku(IwEEa6151>nA_)G0y/a#O])G:Yv1sS00j7,@SX?") (Cert.leaf "!{M>76FZ0U5z4(G)CV7$666t%wE_!y#egC44i>R1N*<(G)=)(y/a#OF=)GmU$96+16sXmCy6v8:3c4>L#OzXP(Ve,Os040:(I(j716KdeTC04QG[,K$9H(43C^") (Cert.leaf "!{Md+HC?#")) (Cert.leaf "!{(;>$,OF=)(GY7HD!jq$tDCX0,ON**")) (Cert.two (Cert.leaf "!{yL1>$W)(==)C?p*a,ON**") (Cert.leaf "!{%j"))) (Cert.two (Cert.two (Cert.leaf "!{%j") (Cert.leaf "!{RkHG~k1zSPjaL,@S:(PjaK6$96u:)4:)99196s0:C=jKKF4i(i911M1W0lC(-`5u4(Y5H39,$hPi4%V#O1WS!)9$M+HG=c(?pa&6>O6Fw-}0:jK,#LHlj#b")) (Cert.leaf "!{U51,@S!)Dx+7,@SS49,$N*<A_By#O$N*<4(4=jL#$9|D!)(md+61F=0YH%A_{j7116v8:Q=,K$,@Sl,@j#b"))) (Cert.leaf "!{j"))) (Cert.two (Cert.two (Cert.leaf "!{j") (Cert.three (Cert.two (Cert.two (Cert.leaf "!(MT!=V9K,$W?E-)DC?b") (Cert.leaf "!(MT!=jLReTD!49,O5$62m4=C=~$#58:d1$d200=)=)>q,@S}C1765H)X?")) (Cert.leaf "!(Mn;>eFDD44:j6L7qW3(SReTD!4`d1$d200=)=)yv1gG(0j765H)X?")) (Cert.two (Cert.leaf "!(MFD!([911s0G!j#58:4(%V,$v>z(4m(3?K$qLgCc)S0[>N*<c=0>1/a&FPcj67|{(?") (Cert.two (Cert.leaf "!(MFD!([911s0G!j#58:4(C?b") (Cert.leaf "!(MFD!([911s0G!j#58:4(C>OktD:C=,K1d1F=)XG,$9F4C(U967HP(%ApB;x1W0l:(x+vFcXD!,qFPV7knG!0G,e11s0^_j6+,.@03i?"))) (Cert.leaf "!{>16+u(=)?EB;x1N*<(l:(R562mP:x1,$MT!(0?Ea$R,@S):d20X?"))) (Cert.two (Cert.leaf "!(Mn;>eTD440j5+7qW3(SC11L9F4DC(VO1egCD)cU$96eHD):4>v5Fl:=)(y8U$#@0D31M$uDZjq7#Os04%A_wa11.62X?p!;>HG{DRM557T44(wa1.LHl0-!U55$9W33Q?") (Cert.leaf "!(=;>91,@S!:44`#Oq$,@SCX(4`dOz0C04>v5,g{4(0:,K1#5$uPC%V6q8G}mY6W0X?"))) (Cert.leaf "a#"))))

private def c9 : Cert :=
  (Cert.two (Cert.leaf "I%j") (Cert.two (Cert.leaf "I4A") (Cert.three (Cert.two (Cert.two (Cert.leaf "IDj") (Cert.three (Cert.leaf "IDML>7T(4P?$#k1s0A_(3?KH1>HG0?") (Cert.two (Cert.leaf "IDU$91W0co;>eW}00j7Wj#b") (Cert.two (Cert.leaf "IDynM71sS!V9WQX?") (Cert.leaf "ID%j"))) (Cert.leaf "IDr+9tD)Dy.OF=3D!)4>K6N***<=0YH%Ap![](iV66v8:Q0?"))) (Cert.two (Cert.three (Cert.leaf "I%r+1>HGS44(j7$9.as?_B4D[9WQ4(j7k67W}P(~$df3XCA") (Cert.leaf "I~9knc(Rk6W00:DMvH0GwE-jq56r+n4D)?EEa&55Fl3A") (Cert.two (Cert.two (Cert.leaf "Ior+ON*<(oxv8:03G!Y67T:0R$6z:C?_!U555H33?") (Cert.three (Cert.leaf "IoxvH?b") (Cert.leaf "Ior+ON*<(oxv8:03G!Y67T:SU96.5H0:)l?") (Cert.leaf "!;>HG(GU5M5H3^_BC?"))) (Cert.leaf "Io?"))) (Cert.three (Cert.two (Cert.two (Cert.leaf "ID!j#") (Cert.three (Cert.leaf "ID!M>ON*<(oxv8:03G!Y67T:SU96.5H0:)l?") (Cert.leaf "!;>HG(GU9v8:04:x$,@SGI,.a1MN*<^E_BC?") (Cert.leaf "ID!d+vH?b"))) (Cert.leaf "I%Ap")) (Cert.leaf "Io;>eTD4`q$,$62?_(C0x9WQ000[$tD=SRO5FC:?_BYL$#O])D):0M.aW:)l?") (Cert.leaf "Io;>eTD4`q$,$6FA_(C0x9WQVHG0?")))) (Cert.two (Cert.two (Cert.leaf "Io;>eTDy2jq9H(C0U9WQ000;>HG{ROf3:?_Y67T:SRO9WQ43?") (Cert.three (Cert.leaf "I~k7FD(P0YL#$WmG0?pIY.@Xo,tCy6>HG::,KH=):Yd+T-P?5KLgCc){MnYvzC(S%V,@Sj776,#$W:CG(>1F=(`eHD(j77dv8:)c3:Y67T:SRO9WQ43?") (Cert.leaf "I~k7T(PV159W3QD?") (Cert.leaf "I~k7T(PV159F44G(Mq6t%A_}C0Y.gio,tCD(Y$M5g%Q^E-%ApI[1s0GI[1,$Na20mc49KRH(IC=x6v5H3S)=0RHApIYd+T-P?5KLHc){M/ahP0A_Y67T:SRO9N*<l43?"))) (Cert.two (Cert.leaf "IDj") (Cert.leaf "IDr+$9u=^EEEEpa617T0m>767T:SRO9WQ43?"))) (Cert.leaf "a#"))))

private def c10 : Cert :=
  (Cert.leaf "b")

private def c11 : Cert :=
  (Cert.two (Cert.leaf "I%j") (Cert.two (Cert.three (Cert.two (Cert.two (Cert.leaf "Io;>eW}00j7T?") (Cert.three (Cert.leaf "I~>Mz(wEEEEI[7K,@S)(0SM.a167T?_):(Rk62m:cj6$9KH(04U$65H)Xo4U>F`5OW0DoXU$,$67HPX0r+HG(`Of3:j#@0GGY1gGZV9WQ0?") (Cert.leaf "I~$xTIcY2j#eT)o`561>nZ}3([s0,kHG)=,tC1e9u=PD0R196eTc)>FoDj7O#55Fl:}G~H%VRMv8:X:):V511W0A_%ApB;,.;H%Q(?") (Cert.leaf "I~>M1F=(wEEEp![vO]PZ0Rk62m:cj6$9KH(04U$65glXo>7T(P>$,g{cd16657T4?E_BG>1s0,kHG)=Cja5O#O])CD>1tD!0y,#5+HG!CC16$,O]){-,.;8U$#@0D330Y1sS!V9WQ0?"))) (Cert.two (Cert.leaf "IDj") (Cert.leaf "ID>71sS!V9WQ0?"))) (Cert.two (Cert.two (Cert.three (Cert.leaf "IDM>19F4G(y.a&62m3(i4V#$9.a20:40`95H3(0m>171KHiX(-!,.q8l?") (Cert.leaf "IDx+1>FowEEpa&7L7T(G!:}j56df3X(?") (Cert.leaf "I~5+L+nPm`9#$#@0c4GvOsSG0Y55H33D?")) (Cert.leaf "IDj")) (Cert.two (Cert.leaf "Io;>eFDD4`L1N*<(CV1R|l00mY662?E_0-YR8cSRO$6s00?pa&8l?") (Cert.three (Cert.leaf "ID;r+,#@X(i(yFo%V,eT)(j7$d7$62mG)S)`6d1s0~HCo0RgCZY66Fw_0-YR8cSRO$6s00?pa&8l?") (Cert.leaf "I~k1>HGSMW)?_BGId+1s0,Os0PD>1KW3X(?") (Cert.leaf "I~5+L+nP?<30M755H33D?")))) (Cert.two (Cert.two (Cert.three (Cert.leaf "I%r+7T(44(j79#5M|=S)49F`5f3QPA") (Cert.leaf "I~9|D?") (Cert.leaf "Iy6+>n4=)A_j#$MdO]C0C?*ato(j7L+9WQXCA")) (Cert.leaf "I%r+7T(44(Rx6f3?E_4D[9WQ4(>775FliXV,qH=(3?b")) (Cert.two (Cert.three (Cert.leaf "I~9|D?") (Cert.leaf "Iy6+>n4=)wpa&11d62?_Xwat~>Fo49,eT)iC>HGUk#5R8ciC`1gG=)cYq15FC:)c3ja5r9WQXCA") (Cert.leaf "I%r+7T(MT!G)9#5M|=S)4C1595f3QPA")) (Cert.leaf "IDj")))) (Cert.leaf "I4A")))

private def c12 : Cert :=
  (Cert.two (Cert.two (Cert.leaf "I(?") (Cert.three (Cert.two (Cert.two (Cert.leaf "I(%j") (Cert.three (Cert.two (Cert.leaf "I(r+9F4DynG)9#O1qF4XZ)95z4=GV$617#$WmCG4%V#@jL>gCG(C4U$M#@0P:%VK2j#58:^_%Vt9|D(?") (Cert.leaf "IU>tD:4Gj$#5+1zS%Q?")) (Cert.leaf "I(r+9WQXCj") (Cert.leaf "I(M>7T(4Dy/B;6f3?E_`5f3QPj"))) (Cert.two (Cert.three (Cert.leaf "I(M>7T(MT!G30[11s0Gj$95f3QPj") (Cert.leaf "I(U9x+no03V7FDRKW3:)9|D(UM+1d20XC:)~>Fo49,eT)i97|iU9$,$62?_(CDR65H)X0`$MHC(CCj") (Cert.leaf "I(r+9WQXCj")) (Cert.three (Cert.leaf "I(r+9WQXCj") (Cert.leaf "I{[eMHC(0G(Rkz(P?5kOO]G~HcGyq55H33A_CV1L79H(G(CAp![,@S!Sj776,qW3lCCj") (Cert.leaf "I{[91,@S!:Apa&1,#LHl0:)UgCCj")))) (Cert.two (Cert.two (Cert.three (Cert.leaf "I(U5>$uDP(>167N*<GD:(R5v8::cYFDRKN**<)(IG~95f3Q4:YL71f3:)X0^pB;gCCj") (Cert.two (Cert.leaf "I(=[17$tDG0SRe,OF=)(0D!x1,@S!Sj776,qFP?<030Y61s0CwB;gCCj") (Cert.two (Cert.leaf "I(=j#") (Cert.leaf "I(=>1797W)Xo)?pB;$N*<D(^"))) (Cert.leaf "I(r+u(ynGj557#eT)4:4`d7KF4(X0`$,$,@0=0Cy6L5H3%QCj")) (Cert.three (Cert.leaf "I(r+u(ynGj557#eT)4:4`d7KF4(X0`$,$,@0=0Cy6L5H3%QCj") (Cert.leaf "I(U5>$uDP(>167N*<GD:(R5v8::cYFDRKN**<)A_)~>Fo49,eT)i975W)=X(%VL67,KFP4X=jL6+HCPZ,q19|oVkn^_):d>HG)VM1zSwa16LH^pazQ~gCCj") (Cert.two (Cert.leaf "I{?") (Cert.two (Cert.leaf "I{U571sS!)`K6s0:=)U$,q7T(-^pa$91z0=C0j6#511s0c0MT!x71sS!V9WQ03j") (Cert.three (Cert.leaf "I{>16+962m)D=)?Epa675,@S40VgCCj") (Cert.leaf "I(r+u(44=,K#O6O,@S!)?_)4U$612j6+HCG!0R5tDP:d+,O])(0I[1K5H3(l3j") (Cert.leaf "I(M6+HCPj")))))) (Cert.two (Cert.leaf "I(%j") (Cert.three (Cert.two (Cert.leaf "I(~$qL+n4349M|=X~$66>HG0[f3:QS?") (Cert.leaf "I(r+u(y2j#O])D!)49d7tDX04%V#$.@XCj")) (Cert.leaf "I(>771>nw_03?**![RF4?pI[7TSC11R5W)=QmM7T(wIYK15#@0D(:0SRe6vgC0D30YMW}-=)(0[$ds?pahP0IYR8cj6v8:3Qj") (Cert.leaf "I(r+u(ynGj557#eT)4:4`d7KF4(X0`$,$,@0=0Cy6L5H3%QCj")))) (Cert.two (Cert.two (Cert.three (Cert.leaf "I(`91knCZ0M#58:D(VO$qtD}=0Md200Cm,#L5W)=VkFo^_)?pa9L65H}3=)UgCCA") (Cert.leaf "IUu(%V,$,$hP=00Y9z=P?*B;.75FlGmM7T(>1#OzXCCm`59F44o>7NOF=3440>1u0vOsSG3r+Fo49,eT)i975N**<):}~gCCA") (Cert.leaf "I(r+u(449#$67HPS>1qHZ^_%VK.eT3Di>65z4::>7q8G^pa9gC{%V,$,.a2X03j")) (Cert.leaf "I(%j")) (Cert.two (Cert.leaf "IUu(C?b") (Cert.three (Cert.leaf "IU9F4DC>O>KF4(:U5g%QGDy.7|GmM7T(MT!,qK62m)(3m>11,Os0P?pB[W0l3j") (Cert.leaf "I(U51F=4U>Fo49,eT)i975N**<):}~gCCj") (Cert.leaf "IUu(C>O>tD:U5g%QGDR6rW):Ci:d67HPj")))))) (Cert.two (Cert.three (Cert.two (Cert.two (Cert.three (Cert.leaf "I=M>u(4DR#$67gCPSU9RgCA_)DRq6z:}D!Y6.O]3G0R62m):YT(MT!,qK62m)(30IM11,Os0P?pB[W0l3j") (Cert.leaf "I=M>u(4DR#$67HPS([>6N**<:X{MW):YT(>1#OzXCC0IM11,OgGP?_B[1KN*<C03Qj") (Cert.two (Cert.leaf "I=^") (Cert.leaf "I=%r+7d200^_B4`q#$9WQ(:)C1>RHA_:,KkFo%V,eT)(m,q7|iDI,.a&8l^"))) (Cert.three (Cert.two (Cert.leaf "I=(Y$69z==lj$,Kz(ICja5>9F4DP?5k16N*<i0X%ApB;>7d200^_By#Of3:4Gve|(:)Cj") (Cert.leaf "IUu(U9R,@S):)DApa&7#kni==jK1#$6OgG(34:Ydz}G![1.a1s0~HlG(C1167HPj")) (Cert.leaf "I=M>u(4DR#$67gCPSU9RgCA_)DRq6z:}D!Y6.O]3G0R62m)mY6z:SU96N*<(S(~$6+6$W)P0-!,.6+1W0l3j") (Cert.two (Cert.leaf "I=([Ov8:}Pj") (Cert.two (Cert.leaf "I=(>1df3X(^") (Cert.three (Cert.two (Cert.leaf "I=iA") (Cert.leaf "I=(VegCDU51717H4?_049,$6+gCC^_~>#@0PD(MF`5g%Q(3?")) (Cert.leaf "I=M1d20XCj") (Cert.leaf "I=M>u(4DR#$67HP0U59|DPm(Y$611F=0:%VK,$#eT)^_G)Apa&9#$xHC?#<=4G[d5FCX(^")))))) (Cert.leaf "I=?")) (Cert.two (Cert.leaf "I=?") (Cert.two (Cert.three (Cert.two (Cert.leaf "I=`$9|D^") (Cert.leaf "I=^")) (Cert.leaf "I=M>9WQXCj") (Cert.leaf "I=x>7T(MT!G}V$x6f3?E_`5f3QPj")) (Cert.three (Cert.two (Cert.two (Cert.three (Cert.leaf "!;>u(44:j6.;+62m:%w-(M#eFD)P:Y6KH(3lj61>nZjq1xtD0I(-,.755Fl3C^") (Cert.leaf "I(;>$,@Sc4C151$W)DI=[7d962m)C0Gj$9d+W)mi4u:d579H(GPj") (Cert.leaf "I=x,tCPj")) (Cert.three (Cert.leaf "I=x,tCPj") (Cert.leaf "Ix>n49,eT)iGMHC(~$xgCCS3j") (Cert.leaf "I=(R9LKH(X(j79H(GPj"))) (Cert.leaf "I=x>7T(MT!G)X9KF`5f3QPj")) (Cert.two (Cert.leaf "I=(Y$6eTc>11z0S49,g(iC19$u`#$,@0=)4i0`9gC(M6K|4iXApa&$9|D^") (Cert.two (Cert.three (Cert.leaf "I=U$9,$62?_i4h9|D^") (Cert.leaf "I=U5$R7TZG)wa.5@j#b") (Cert.leaf "![](C?b")) (Cert.leaf "I=(R$9|D^"))) (Cert.leaf "I=M>9WQXCj")))) (Cert.two (Cert.two (Cert.three (Cert.leaf "I([>R8c:wEa5+1>FowE_)waRdf3XDI>7LHcj61F=0-YR8cj6v8:3Qj") (Cert.leaf "I=M>u(ynG,OOgGi4:[1$KH(m)?pa5L1d20XCSU51,tCCD(`91$N*<4=0R9|D0-Y657T4:0RO5H}l3j") (Cert.leaf "I=U$9,kz(o03Cja76+OW0oGV$67,g{00[$,@S=0cj6OdMT!(C=)UH11$K6f3?E<i4U>.aF(:i(R6,$9F4C(I`5f3Q4U$6,@0A_cYT(M/a1F=}U5KF4(y89|D!3Qj")) (Cert.three (Cert.leaf "I=M>u(y2j#O])o[7tD0SPC1>1gG>1s0,OgGPPPV19OsSi0,$.@XCj") (Cert.two (Cert.two (Cert.three (Cert.leaf "I=,K9L>n4^_(P?5e,$,OgGPZi>6OKN*<CXDI,#L,O])(0I[1K5H3(l3j") (Cert.leaf "I=x6+HCPj") (Cert.two (Cert.leaf "I=4?") (Cert.leaf "I=4>v>dz}CP(:,Kz(I,#L,KH=)%Q%A"))) (Cert.three (Cert.leaf "I=M>u(4D`Ods?_)D!j6+#5$#g(D=)>d6f3?<(I=0MdK5H3(Pmx7T{?pIY,#$9F4l(U96N*<(0>16sXm{i`66R$6s00l3j") (Cert.leaf "I([>RF4::wE_)>6+|=)C1k91f3:)(Z311kz(40C17v56N*<(:?_=,K5g%Q(I,#L,O])(0I[1K5H3(l3j") (Cert.leaf "I=x6+HCPj"))) (Cert.leaf "I=^")) (Cert.leaf "I=>7#L+no,K,eT)(3ox,$#@0GIP?E;51,tCCD(`91$N*<4=0R9|D0-Y657T4:0RO5H}l3j"))) (Cert.leaf "I=?"))) (Cert.three (Cert.two (Cert.two (Cert.leaf "IZj#b") (Cert.three (Cert.leaf "I([>R8c:wEa5+1>FowE-Blj$Rdf3XD-M7LHcj61F=0-YR8cj6v8:3Qj") (Cert.leaf "I=Y,eT)(Sx+6W00:(U51,tCCD(MW}IYLHcj6z?E-!Y657T4:0RO5H}l3j") (Cert.leaf "IZr+975Fli(Z)`KR8c)iyL6f3?p;|=4:j6M>Fo4wEEEaMW):YT(M,.a2X0w;&HG3j"))) (Cert.leaf "IAp")) (Cert.two (Cert.leaf "IAp") (Cert.two (Cert.leaf "IZj#b") (Cert.three (Cert.two (Cert.two (Cert.leaf "I(Ykz(PSc[7|(RHA_[1.a1s0~HlG(=x.a&W3Pj") (Cert.leaf "IZ`5O]4D[9F4Gve|(:)%M+1uS4ApB;#$9H(iC?egC4?")) (Cert.leaf "IZU9#5MT!%Q4(M,eR8cX(m,q755H33Dy8U9|D3%j")) (Cert.leaf "IZ>767HP(-!x11,Os0P?pB[W0l3j") (Cert.two (Cert.two (Cert.three (Cert.leaf "IZy#OL+62m:404Cja#OeHD)P15>1>FowEE_jL1$61s0CG!G%VL#$662?EE-C4?") (Cert.leaf "IZ`5OW0Doj#") (Cert.leaf "IZx1d20XCj")) (Cert.three (Cert.leaf "IZx1d20XCj") (Cert.leaf "IUu(iU99$662?E_DCDRRdd2000:U59|DP0Iy#e$,O])(G)P>$676s0?_)4=jL#OL+62m:404Cja#OeHD)PUO],Kknc:x2j#OzXDI,.a&8lyn,K,O])(3%j") (Cert.leaf "I=YKtD)(V9762m0=4Cwa51>FoApa&1#5|:}0-y#e$,OF=)(G)P>$676s0?_j#@0Dyn(j771#eT)CC%j"))) (Cert.two (Cert.three (Cert.leaf "I=YKtD)(SC11R9,$hPiD!ZVu9q662?E_)`,eT)icd$,O1F=X{MW)?_!U5$9F449#$,O])=)44(Y5g%Q4U$676s0?_j#@0D%Ap") (Cert.leaf "IZx1d20XCj") (Cert.leaf "IZU557,@S044U$676s00I%V,OOz0G)(0[s0,OgGP4C?")) (Cert.leaf "IZ(Y$679H(G:G,OeHD)P?")))))) (Cert.two (Cert.two (Cert.three (Cert.leaf "IZx>9WQXCj") (Cert.two (Cert.leaf "IZU59LHc)4DM,eR8cXU$,@Scd16LH^E_BG}[d17H40=cYF`u==jK1#Os04i?pa1eMHC(0G3?") (Cert.two (Cert.three (Cert.leaf "Ix>n49,eT)iGMHC{[O7H4:)Ap!Y1#@0CCC?#") (Cert.leaf "IZ`u=>7Na20:)yvzC(:ApI[7$6,@0A_G0R,K66Fw-BC4ApB;#$,tCccd1$6>HG:=,K5MT!G0=y#$,$to:)C~$v7NB;HC?#p<3%j") (Cert.leaf "IZd+,tCPj")) (Cert.three (Cert.leaf "IZd+,tCPj") (Cert.leaf "Ix>n49,eT)iGMHC{[O7H4:)Ap!Y1#@0CCC?#") (Cert.leaf "I(;>$,@Scy#5,@SiC1$W)~>Fo,KtD3D(A_[1q5g%Q=S49,$.;&7W}3G3j")))) (Cert.two (Cert.two (Cert.leaf "I=[11s0GV>Fo49,eT)i97|i{A_[1q5g%Q=S49,$.;&7T(%w-)C1O$R5f3QG3j") (Cert.leaf "IZ`h9|Doj#")) (Cert.leaf "IZU59LgCc)4DRx6u:0IojL.6+H%Q9|DoYM$KF4(G!P?5K$xHC?#<:Xj"))) (Cert.leaf "IZj#b")) (Cert.leaf "IAp")))))

private def c13 : Cert :=
  (Cert.two (Cert.two (Cert.three (Cert.leaf "a#") (Cert.two (Cert.leaf "IAp") (Cert.two (Cert.three (Cert.two (Cert.leaf "I(;L+nP:jqku(P?55+eTDGjk62m:^Epa.a7H4(-U5$9N*<l3j") (Cert.two (Cert.leaf "IZ`h`,eT)iP1$M+nDwa7715f33:C4?") (Cert.leaf "I(;L+nP:jqku(P?55+eTDGjk62m:^Epa.a7H4(-y#OeTG)P15>,$9H{0:G%VM$6.a20mi(0j7#kHG)40v9,eT)iP1$M+nDwa7715f33:C4?"))) (Cert.two (Cert.two (Cert.leaf "IZ>76L+n4X0?EEa1M#@0P0Iy#OeTG)P>9O7gC4:i(R6,@0A_):d>$,$W?E_)49dz}4(VO]~99,@S)o,KW3`1F==ApB;6,OgG43GM97Ho)(Zd+,.af300mC?b") (Cert.leaf "IZ`u9dz}%M+nDU57d200c%ApB;,.aR8G!D33VL#$MT!iA_j#$KxgCC?#<34?")) (Cert.leaf "IZ>76L+n4X0?EaMN*<^_!U5$9N*<l3j")) (Cert.two (Cert.leaf "IZ>76L+Fo4X0?EaMN*<^_!U5$9N*<l3j") (Cert.two (Cert.leaf "IZ>76L+Fo4X0?EEa1M#g(P0Iy#OeTG)P1$9qknc)C=jKx662?E_X4G>159762m0=G^Ep!Y$,$.7FP0Q%M+nDR,eW)S)=C17H4?") (Cert.leaf "IZ`u([9F4G(R$#$97Ho3D0I,.a&19,$hPiG(-B,.[,#5H0mVu(y2j#O])D!X~$MT!^pa511vgC0D-B,.K,O])(33M+nDR,eW)S)=C17H4?")))) (Cert.leaf "IZj#b"))) (Cert.two (Cert.two (Cert.leaf "IZj#b") (Cert.three (Cert.leaf "IZM7xHC?#<)Cj") (Cert.leaf "!;r+n444V#eH449#58:4lVLrFo4P?$#e#$hP40yd1zX0C%VRMHCi::YtDSx+6q8G}:(R5LHc`51sSD){M/$u3(3?#") (Cert.leaf "I(;L+nP:j6+.@XD-,.78Cj"))) (Cert.leaf "IAp"))) (Cert.three (Cert.two (Cert.leaf "I=?") (Cert.two (Cert.three (Cert.leaf "I=>7xHC?#<)Cj") (Cert.leaf "!;r+n444mj#g(R5>W):4CV191eTG=wEB;$#5|:0C?b") (Cert.leaf "I(;L+nP?*B;.@XDI,.a&8Cj")) (Cert.three (Cert.leaf "I(;L+nP?*B;.@XDI,.a&8Cj") (Cert.leaf "I=>7xHC?#<)Cj") (Cert.leaf "!;r+n444V#eH449#58:4CV191eTG=wEB;$#5|:0C?b")))) (Cert.leaf "a#") (Cert.two (Cert.leaf "I=?") (Cert.two (Cert.three (Cert.two (Cert.leaf "I=^") (Cert.leaf "I=`$9knciV6,$vH0P4=,K,#@X(^")) (Cert.two (Cert.leaf "I=`9,eT)ioM715f33:C~>Lz(^EEEEE![6,$hPw-BU55H33^") (Cert.leaf "I=^")) (Cert.two (Cert.leaf "I=^") (Cert.leaf "I=`$9knciVR9gC(Cja5rn43=0jL+$.#$uQocx97662?E_?_~$#O7TXD}I,#L9,$N*<w-3=~$6+$#O])D3D)V67FD:jKdz}Pr+Lz(^EEEEE![6,$hPw-BU55H33^"))) (Cert.leaf "I=Mr+tD:44`#Odz)X(ynG,OO$N*<4Z)%ApB;#59|D=)99$MHC(C1z0CGY7ds?_%VtD0-=,K59N*<l3mU55gl3j"))))) (Cert.two (Cert.leaf "I(?") (Cert.three (Cert.leaf "a#") (Cert.two (Cert.two (Cert.leaf "I(%j") (Cert.leaf "I(r+>tD:44`#Odz)X(yn%V,eN*<Gi4`#59|D=)99$MHC(C1z0C4U$M#@0P:%VK2j6+HCDi>R8c:>7q8G^pa9HU>62m:4Cwa961RF40I(j71R|l00-`59N*<l3j")) (Cert.leaf "I(U>Mu(wEEEpa&M>5H3Cl4M+>HG(4wad>9WQXiG;>5>nG?Ep![66W0QCCj")) (Cert.two (Cert.two (Cert.leaf "I{[>62m:wEa$,KH=)UHCj") (Cert.leaf "I(U>M9F4DwEEEpa&xW)m)D>1vzCZ0M#5FcDi>R,#Oz03(C0Y#$to)^pB;|=,KH=)UHCj")) (Cert.two (Cert.leaf "I(%j") (Cert.three (Cert.two (Cert.two (Cert.leaf "I(4j") (Cert.leaf "I(4>,$9u=(?EEa,$9z=(VeH`z==jK1,.a&8lc3=,K1LgC^_=[11$v8:m}0-B,.[vFc}Q?")) (Cert.leaf "I>7T(D0;>$#g(D},$,$d+T-(0C11#L#eT)43=0I[1v8:)?Ea&$,g{%Q?")) (Cert.leaf "I(Rkn%V,eT)(m~>#g(PDR617gC4X(j7k6W00:oVkFo^pa591W0c4:Yd200^paOsS0Y9z=P?5d#@0Gm,q8Cj") (Cert.leaf "I(%M+6>HG::,KH=)UHCA")))))))

private def c14 : Cert :=
  (Cert.leaf "b")

private def c15 : Cert :=
  (Cert.leaf "I?")

private def c16 : Cert :=
  (Cert.leaf "-?")

private def c17 : Cert :=
  (Cert.leaf "b")

private def c18 : Cert :=
  (Cert.two (Cert.two (Cert.three (Cert.two (Cert.leaf "-(ML1>nwE_0>1dhPX9$MHC(C1z0GIU5u49#O])`v8:04D>1v,KgC=)ZDRtD)?pa7$,@SG}[d,$hP=U5H3Gydz}CG[R8^_(R9F`5H3(:U5g%QCj") (Cert.leaf "-(?")) (Cert.two (Cert.leaf "-(?") (Cert.leaf "-(r+>,kHG)(:4449#O57KH(0:C449#k#g(PC4`,.;&HG30U5H3Cj")) (Cert.two (Cert.leaf "-(M>L+7T(4cSM.a&|^pa$tD(4D>1v,KH=)ZDRtD)?pa7$,@SG}[d,$hP=A_j#e#O])40yd1F=}C%V6$W)Pj") (Cert.leaf "-(?"))) (Cert.three (Cert.two (Cert.two (Cert.leaf "-=>1>HGSMW)?pahPj") (Cert.three (Cert.leaf "-([k$uD4SRHwa$#kHG)`8Pj") (Cert.two (Cert.two (Cert.leaf "-=)j") (Cert.leaf "-=)r+17TS49,@S)49/6kHGl0^")) (Cert.leaf "-=V5L>gCG(Gj51>17TSDR,@S)m):j65k62m:G3ja.$9F4Cj")) (Cert.two (Cert.leaf "-=V5L>HG(Gj5>9WQXD^") (Cert.leaf "-=jLMFD!49tD)~$6M$v8::3A_%VKd9z=(cCja5#OzXDVe1d20XCD[5,g{o0Gj571d+gCl=3~$,O])(GY7H17gC4:m~$#OWSojL#LgCC:(0[9ed200ci0U5#5LHci(CV16sXm,#$hPj")))) (Cert.leaf "-=;>kOz0DP?EEIY66v8:Q0S>1#58:(3V1>HGSMW)?pahPj")) (Cert.two (Cert.leaf "-=[1>9u=4DiV667H43?Ea5+#@0P{>1#58:(3V1>HGSMW}-[1K#@04C?_BY69N*<ll3j") (Cert.two (Cert.leaf "-=>1>HGSMW}IYLHcSy,#5$u43{j711K#@04C?_BY69N*<ll3j") (Cert.three (Cert.leaf "-([O]G(`5rK62m)(:P1e$6z:GGjf30[>HGSMW):YFDMK|40A_!Y69N*<ll3j") (Cert.two (Cert.leaf "-=V>vH0G,kHG)(^") (Cert.two (Cert.leaf "-=)9$,kHG)(^") (Cert.leaf "-=)j"))) (Cert.leaf "-([OF=G(Mdf3XPj")))) (Cert.two (Cert.two (Cert.three (Cert.two (Cert.two (Cert.leaf "-=)j") (Cert.leaf "-=)r+17TS49,@S)49F49K#$9WQ(:=x#@043^")) (Cert.two (Cert.leaf "-=jLMT!4C1k67MT!4X?E-`5$.aF(::C11>6qW3(CC(C171MFD!w_`5$tD4C1>,$,K$62ml^_)GM$,$9|`H{(C(VO197T=Z03ja7#51q62m)X4:(Y$6R8^E-)~$6O1W0A_}~Hcd6$uc[>HGSMW}-,.eH4(^") (Cert.leaf "-=0YH%Ap![]x#@043^"))) (Cert.two (Cert.leaf "-=V>,$9tD)C(:y#$#$Wm}40[]x#g(43^") (Cert.leaf "-=jLMT!49tD)~$6K5+z(G03ja79u=4Zj6+,tCP?e16+u(=)m,#O167H43CC(%VM962m)DRd1zX0%A_49K6+v8:X040yqq,@S},@S(0jL+1#@0CC?#_(0[$611s0G)G[q8G)Cj")) (Cert.leaf "-U5knG)ZV9.a#@0G)uG!M117T0S>1#5|:}3j")) (Cert.leaf "-=>1>HGSMW):YFD(M2jq8GA_!Y69WQl3j")) (Cert.two (Cert.three (Cert.leaf "-ApI;>OL|w_}j$9F440[q8G)Cj") (Cert.leaf "-U5kn%V,eT)(:C0V$97FD=^pa5$R1W0G)uc[>HGSMW)?pI[17T0S(>1#$.78CX03j") (Cert.two (Cert.leaf "-ApIYL1sSIP:Y6.5FG!}j$uc[>HGSMW):YFD(M2jq8Gwa7H4(4?") (Cert.leaf "-w"))) (Cert.three (Cert.leaf "->L+z(4c00j7RO11f3:=(3?#_U>,eT)(:y#$dN*<=X49,#LHlS%ApB;#LHC:(x+Lv8:X(:ojK97N*<G)D!,q#kHG)`84c[>HGSMW):YFD(M2jq8Gwa7H4(yn,K,eT)(3%j") (Cert.leaf "-=;L+7OsS=04%V#$6FA_P?5,$9R8c)C{>1#5W)G)Cj") (Cert.two (Cert.leaf "-ZM1>HGSMW)?pI[17T0SR9z=o3ja$,$,q5FlG3j") (Cert.leaf "-U5knG)Z`9.a#@0G)uGIx117T0S>1#5|:}3j"))))))) (Cert.two (Cert.three (Cert.two (Cert.two (Cert.leaf "-4>Mkz(P:0M,tCP?Ep*avzC(;>gCG(>1F=(`eHDi911,KFPCUO5H}C:0I,#L#@04QA") (Cert.leaf "-4j")) (Cert.two (Cert.three (Cert.two (Cert.leaf "-DY5MHC(40vzCApa&,O>nZ`u=,K,K$W)i(o00MR,$N*<w-0m,q78U9|D)m%ApB;.[W0%Qij") (Cert.two (Cert.leaf "-%Ap") (Cert.leaf "-DY5MHC(40vzCApa&,O>nZ`u=,K,K$W)i(yFo(j71#$9F4CCCZ,q78U9|D)mD!j6+.[W0%Qij"))) (Cert.two (Cert.leaf "-oYv>|Z3(0R1v8:}Xj") (Cert.two (Cert.leaf "-oj#") (Cert.leaf "-oM>5W)=mV9F4DCjaO1R8GI=jK166+|=QXj"))) (Cert.leaf "->L+z(4c0y.a&5Fl^EE-U5knG)9#O1N*<(Z)4%V#OWS40[.a9H{(^paOMW)?E-!C?b")) (Cert.leaf "-~>LL+nP?<0M#$,$to:)C?EEE5ku(PC?6L1>tD:U5g%QG(Cjak5H3C%j"))) (Cert.two (Cert.leaf "-~5+>HG(Gj$M+O]D4Zjq96eHD):DZjq115gl0=Cja59eTocj65keTDPApIYW}3?$#$hP%j") (Cert.leaf "-%r+L+7T(4cSM.a&|^pa$tD(MT!G)96+$.a20:S)4`#5uC4y,kHG)(:x617T0:0Id+1.aN*<=}C496$W)P%A")) (Cert.two (Cert.two (Cert.leaf "-4j") (Cert.three (Cert.two (Cert.two (Cert.leaf "-4%j") (Cert.leaf "-4`q8^")) (Cert.leaf "-4U>N**<)^")) (Cert.leaf "-49,kHG)iA") (Cert.two (Cert.leaf "-4>LM1F=(wE_0R$99#@04P19F4GP?E*;+$R9F4D!^EE_U$u9dz)Vv8:X(yN*<cxOW0oD3?615rnP~5+q6s0:)(0:3ja$#ktD:U5g%QC%A") (Cert.leaf "-4U>N***<4?")))) (Cert.two (Cert.three (Cert.leaf "-yL1>FowE-B=)Vv#eT)D!,q6+1W0l(^EB;df3XP%j") (Cert.leaf "-~$xMT!4i:j67$,$,@0=0GV9OsSi(R6L5H3%QD)j") (Cert.two (Cert.leaf "-DR,kHG)ij") (Cert.leaf "-D?"))) (Cert.three (Cert.leaf "IYT(GU5,g{R5rnPi(j7$tDG0R#LHC:C?b") (Cert.leaf "-D;>$R9F4D!^EEEpa$x7H%Ap![]{ReHD(i97R8cj6v8:33ij") (Cert.leaf "-%r+17H4?_B4~$61q,@S)X=jL#@0P(DY5qtD)SCAp![,g(M#O])P?<V5g%QC%j"))))) (Cert.leaf "-^")))

private def c19 : Cert :=
  (Cert.two (Cert.two (Cert.leaf "-^") (Cert.three (Cert.two (Cert.two (Cert.leaf "-DY96rnD0S0j76L#$62?_PA_0R5M62mmGj5eKgC(0:PjaK5H3ij") (Cert.leaf "-~kL+7T(4c0l,@0R9v8:0P?*;+MHC(:~$,KK,@S)(3D3?6>7FDRtD)?_YMT!P?*B;d+gCl{C116R8G-BY656s00waz3Q%j")) (Cert.two (Cert.leaf "-4j") (Cert.leaf "-49tD)A"))) (Cert.leaf "a#") (Cert.two (Cert.two (Cert.three (Cert.leaf "-~>#@0Py6L+n4X?pB;|==,K$95g%Q(:)VKkFocCjaf3(;>gCG(>1/;Hl(I{j776L5H3%Q^") (Cert.two (Cert.leaf "-D?") (Cert.leaf "-~5+1>FowE_3ja5$MMT!4ZQVH17$6FZGj5e,kn(?_}mj6+#e562m4XPja6+1v8:}3%j")) (Cert.leaf "-~>#g(Py6L+Fo4X?pB;|==,K$95H3(VO]DApB;6eHD)m`5g%Qij")) (Cert.leaf "-D[>M|=0:wEa95g%Qij")) (Cert.two (Cert.three (Cert.two (Cert.leaf "-4>KkncCjaf3U>6FZ:y#$vFc)(G`$62mCGjO>17TSDR,@0R5W)=QXA") (Cert.leaf "-4U>W):G;>9,@S)DRW3=[76s00I(iV66,OgG4Q0?")) (Cert.leaf "-49MO]DApB;6eHD)m`5g%QiA") (Cert.leaf "-4>KkFocCjaf3r+6u::4ojK9.;HlDMK|40=[7TSDR,@0R5FllXA")) (Cert.leaf "-4j"))))) (Cert.two (Cert.three (Cert.two (Cert.leaf "-(?") (Cert.two (Cert.three (Cert.leaf "-(>1>7,@SSDR,$N*<A_BwEEpB;6s0mx1v8:}3j") (Cert.leaf "-U$9F44(%V,$,$9MT!D^E-j6+5.;HlP=00Y91N*<(c=V5#$MW)?E-BDCV165z4?_(M#e#@040`gC(%waM67HP=U$9tD)4(Gjk66#@0%QCj") (Cert.leaf "-U$uDr+5LgCc4:4496+5#@0Dl49v,O]){X`65$,@S4Zd+,OF=)(0-Dj7O661F=0-!,.q$KF4(l3:~>#$Wmd+#@043:oVk.6z3:},eH4Cj")) (Cert.three (Cert.leaf "-(U5r+KF4(:4P`7$6s00P(U5151z040`gC119R8c)G00[$q|CG!)>#@0P40[xFDIwEa$6>HG:,KRHA_3Cj") (Cert.leaf "-(>1>7,@SSDR,$N*<A_BwEEa6L+n400Rv77HD!3iV6s0mx1v8:}3j") (Cert.two (Cert.two (Cert.leaf "-U$9F44(CU>66#@0%QCj") (Cert.leaf "-{>1xFDIwEEaR1kHGGZ(R9WQVHCj")) (Cert.leaf "-{Y9H(GM91f3:)(ApB;6eHD)mCV1xFDIwEa$6>HG:(U51#eH4D){MNa&8C(3j"))))) (Cert.two (Cert.two (Cert.leaf "-(UM+z(`eHDiC?p!YFDRKF4i0[M6W0003>5>HG4(`OW0D!X`6,g{Y9H(G(iU$,@Scd1MNa&8C(33D>1,$97FD=(0?EEa67N*<G~HCj") (Cert.three (Cert.two (Cert.leaf "-(^") (Cert.two (Cert.leaf "-(x+tD:oV5RRF4:):4:Yd200^paOsS:x6s0m%VtDVOL7W}3=jKF4(i>69R8c)cVk6f3?Ep<C?") (Cert.leaf "-(~k17T0R1s0=(R|lS)j"))) (Cert.two (Cert.leaf "-(`k$,@Sccd1gG~95f3Q4?") (Cert.leaf "-(^")) (Cert.leaf "-(MxMT!4(3ja7$,$,@0=0GIU5u49#O])`v8:0`OsSi`6L5H3%QPj"))) (Cert.leaf "-(?")) (Cert.leaf "a#")) (Cert.three (Cert.leaf "a#") (Cert.two (Cert.two (Cert.three (Cert.leaf "-=>1>HGjO]GIYLHcS`O$662?E_{Re$RF4:G~HC?pBYMT!P?5L65H}3=y#g(P4([$9N*<%Q(^") (Cert.two (Cert.leaf "-=UkMHC(:^pa9#5R8ci4h>#@0P4([$9N*<%Q(^") (Cert.leaf "-U$uD=xTI,#LL,KFPP(0-B,.[RHApa&tDQG,eH4Cj")) (Cert.leaf "-=>1>HGjOF=G[v8:}3j")) (Cert.three (Cert.leaf "-U$u`Mz(w-?Ea11>HG0X0[6gG):[>HGjOF=G[v8:}3j") (Cert.two (Cert.leaf "-=Vk#g(P4(>1v5Fl:CD[9,@S)Gv8:)?") (Cert.leaf "-U$9F44(Ap![6gG)mx1uS(0[$6,.a&8lG3j")) (Cert.two (Cert.leaf "-U$uDAp![6gG)mx1uS(0[5+55H33G3j") (Cert.leaf "-=Vk#@0P4(>1v|:CD[9,@S)Gv8:)?")))) (Cert.two (Cert.three (Cert.two (Cert.leaf "-U$uD(VOs0,eH4Cj") (Cert.two (Cert.leaf "-U$uDi>6k62m:C%wB;5#eKH(004:j6,eH4Cj") (Cert.leaf "-ZU9#5R8ci4h>#@0P4C?b"))) (Cert.leaf "-=Y,OzX(SRO7tD00y.az):(3V1>HGjOF=G[v8:}3j") (Cert.two (Cert.two (Cert.leaf "-U$9F44{0[5+|A_=jL6RF4Vq8G%Q([uS(%VK1R,tC4(-(?EaO$6,.a&8lG3j") (Cert.leaf "-ZVh>#g(P4G[dL7HDI(Cwa$6117T00:(M#$#$hPc>17TS49,@0R5Fll0`k$uD430j7.;&HG)?")) (Cert.two (Cert.leaf "-ZU9#kn(j71,KFPCC4`8>#g(P4C?b") (Cert.leaf "->1>u(D{l,g(RuZ,q#$,$62?_=)D(M.59,@S)43%Ap![#57TCCl?")))) (Cert.three (Cert.two (Cert.two (Cert.leaf "-U$9F44{ROq8G)%ApI[>HGjO]GIYLHcS(j711KRF4:)Z=)Vv#$,@0=jL65H}3=y#g(P4~$6>HG:cYNa&8Ciy,k1s0A_(?EEav8:)^") (Cert.leaf "-A_j#")) (Cert.leaf "-w")) (Cert.leaf "-U$uD(MT!d+L,KFPP(0-,#L1RHApa&tDQG,eH4Cj") (Cert.leaf "-=Y,OzX(SRO7tD00y.az):(3V1>HGjOF=G[v8:}3j")))) (Cert.two (Cert.leaf "-=YL,kn(?E_03?K9L+n43m,q1s0=`|oYKgC(0j7vH0G?pI[>HGSMW):YFDRtD}-Y69F49tD)D!=)9$K.O]3D(MF~$#O])D3?_BY656s00waz3Qj") (Cert.two (Cert.leaf "-=>1>HGSMW):YFDRtD}-Y69F49tD)D!=)9$K.O]3D(MF~$#O])D3?_BY656s00waz3Qj") (Cert.three (Cert.two (Cert.two (Cert.three (Cert.leaf "-(Y9O7T0oP?p<jL16gG):[>HGSMN;Hl4(^") (Cert.leaf "-U>KtD)(:4waM75H349#@04%A_U59v1sS0044:Y6+#@0P0^pa5OxHC?#<4(^") (Cert.two (Cert.leaf "-=0R$KN*") (Cert.leaf "-=0?"))) (Cert.leaf "-=0YH%Apa&$KF4(^")) (Cert.two (Cert.leaf "-=)9$KF4(^") (Cert.leaf "-=)j"))) (Cert.two (Cert.leaf "-M7T(Z~$M16sXm,#$9F4l(oVk2j#$,@0=)Z)>#5$,@SD)C`15+5H3C?E-B(0[$RzZCw;&#515H}G)c[>HGjk$uD40?_j#$6#kHG)Cj") (Cert.two (Cert.leaf "-=Vk6+$uD={l,@j#O5M+HG=Gl?pIY6+#@0P0xtD0I`55Fl3>$,@ScG,O$W)D^") (Cert.leaf "-=0YH%Apa&$tD^"))) (Cert.two (Cert.leaf "-=V9K,@S)i`61L+n40GC111$6s00:jtD^") (Cert.leaf "-MMrn4DCApa&,@S3%V6,O5glSZ~$M16sXm,#$u3>1F=(Dm)95111KW303?_BU9#kHG)44:M75H34(Ap![6gG)mx1uS(0[$62j#@0G3j"))))))))

private def c20 : Cert :=
  (Cert.leaf "p")

private def c21 : Cert :=
  (Cert.leaf "BA")

set_option Elab.async false

include hb in
private theorem P0_ok : Descent P 2 3 :=
  check_sound hp hb c0 2 3 (by decide +kernel)

include hb in
private theorem P1_ok : Descent P 16 4 :=
  check_sound hp hb c1 16 4 (by decide +kernel)

include hb in
private theorem P2_ok : Descent P 32 12 :=
  check_sound hp hb c2 32 12 (by decide +kernel)

include hb in
private theorem P3_ok : Descent P 192 28 :=
  check_sound hp hb c3 192 28 (by decide +kernel)

include hb in
private theorem P4_ok : Descent P 192 92 :=
  check_sound hp hb c4 192 92 (by decide +kernel)

include hb in
private theorem P5_ok : Descent P 192 156 :=
  check_sound hp hb c5 192 156 (by decide +kernel)

include hb in
private theorem P6_ok : Descent P 192 60 :=
  check_sound hp hb c6 192 60 (by decide +kernel)

include hb in
private theorem P7_ok : Descent P 192 124 :=
  check_sound hp hb c7 192 124 (by decide +kernel)

include hb in
private theorem P8_ok : Descent P 192 188 :=
  check_sound hp hb c8 192 188 (by decide +kernel)

include hb in
private theorem P9_ok : Descent P 192 8 :=
  check_sound hp hb c9 192 8 (by decide +kernel)

include hb in
private theorem P10_ok : Descent P 192 72 :=
  check_sound hp hb c10 192 72 (by decide +kernel)

include hb in
private theorem P11_ok : Descent P 192 136 :=
  check_sound hp hb c11 192 136 (by decide +kernel)

include hb in
private theorem P12_ok : Descent P 192 40 :=
  check_sound hp hb c12 192 40 (by decide +kernel)

include hb in
private theorem P13_ok : Descent P 192 104 :=
  check_sound hp hb c13 192 104 (by decide +kernel)

include hb in
private theorem P14_ok : Descent P 192 168 :=
  check_sound hp hb c14 192 168 (by decide +kernel)

include hb in
private theorem P15_ok : Descent P 32 24 :=
  check_sound hp hb c15 32 24 (by decide +kernel)

include hb in
private theorem P16_ok : Descent P 64 16 :=
  check_sound hp hb c16 64 16 (by decide +kernel)

include hb in
private theorem P17_ok : Descent P 192 48 :=
  check_sound hp hb c17 192 48 (by decide +kernel)

include hb in
private theorem P18_ok : Descent P 192 112 :=
  check_sound hp hb c18 192 112 (by decide +kernel)

include hb in
private theorem P19_ok : Descent P 192 176 :=
  check_sound hp hb c19 192 176 (by decide +kernel)

include hb in
private theorem P20_ok : Descent P 32 32 :=
  check_sound hp hb c20 32 32 (by decide +kernel)

include hb in
private theorem P21_ok : Descent P 4 6 :=
  check_sound hp hb c21 4 6 (by decide +kernel)

include hb in
private theorem root_sound : Descent P 1 3 :=
  (splitTwo (P0_ok hp hb) (splitTwo (splitTwo (splitTwo (P1_ok hp hb) (splitTwo (P2_ok hp hb) (splitTwo (splitThree (P3_ok hp hb) (P4_ok hp hb) (P5_ok hp hb)) (splitThree (P6_ok hp hb) (P7_ok hp hb) (P8_ok hp hb))))) (splitTwo (splitTwo (splitTwo (splitThree (P9_ok hp hb) (P10_ok hp hb) (P11_ok hp hb)) (splitThree (P12_ok hp hb) (P13_ok hp hb) (P14_ok hp hb))) (P15_ok hp hb)) (splitTwo (splitTwo (P16_ok hp hb) (splitThree (P17_ok hp hb) (P18_ok hp hb) (P19_ok hp hb))) (P20_ok hp hb)))) (P21_ok hp hb)))

include hb in
/-- **Level 4 suffices.** A shortcut-invariant label with `P 1` and the level-4 binary comparison
holds at every positive integer. -/
theorem label_of_binary (h1 : P 1) : ∀ n, 0 < n → P n := by
  have D := root_sound hp hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with small | big
    · have : n = 1 := by omega
      subst this; exact h1
    · obtain ⟨y, y2, ylt, imp⟩ := D (n-2)
      have ex : 1*(n-2)+3 = n+1 := by omega
      rw [ex] at ylt imp
      have hy : P (y-1) := ih (y-1) (by omega) (by omega)
      have := imp hy
      simpa [F] using this

omit hp in
private theorem reaches_invariant (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

omit hp in
/-- The Collatz conjecture is equivalent to the level-4 binary comparison. -/
theorem collatz_iff_binary :
    (∀ n, 0 < n → ReachesOne n) ↔ Binary ReachesOne := by
  constructor
  · intro H u hu _
    exact H _ (by omega)
  · intro h
    exact label_of_binary reaches_invariant h ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

omit hp in
/-- The Collatz conjecture is equivalent to the forward tower jump at crests divisible by `3^4`. -/
theorem collatz_iff_level :
    (∀ n, 0 < n → ReachesOne n) ↔ DeepTowerJumpTwo.LevelAt 3 ReachesOne := by
  rw [DeepTowerJumpTwo.levelAt_iff_binary_compression reaches_invariant 4 (by decide)]
  exact collatz_iff_binary

#print axioms label_of_binary
#print axioms collatz_iff_binary
#print axioms collatz_iff_level

end CollatzConjecture.TowerJumpLevel4
