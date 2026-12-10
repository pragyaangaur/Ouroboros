import Collatz.Community.Ledger.DeepTowerJumpTwo

/-!
# The ternary tower comparison at height 3 is the Collatz conjecture

Same method as `TernaryTowerG2`, at height 3: the comparison `P (27 w - 1) → P (243 w - 1)` for
every positive `w` (the forward half of Anton's comparison (K) at `t = 3^3 w - 1`), with shortcut
invariance and `P 1`, gives `P n` for all positive `n`. The certificate is a split tree whose leaves
carry move words. To keep the source short the words are stored compressed by a fixed substitution
table, `expand` restores them, and `check` replays every leaf. One kernel evaluation per piece of
the tree checks it.
-/

namespace CollatzConjecture.TernaryTowerG3

open TowerJumpIsCollatz

private abbrev F (P : ℕ → Prop) (x : ℕ) := P (x - 1)

/-- The ternary tower comparison at height 3. -/
def Ternary (P : ℕ → Prop) : Prop := ∀ u : ℕ, 0 < u → P (27*u-1) → P (243*u-1)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Ternary P)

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
  | .binaryDown => (x.1/9,x.2/9)

private def permitted (m : Move) (x y : Aff) : Bool :=
  match m with
  | .halfOdd => aligns 1 x 1 2 y
  | .invHalfOdd => aligns 1 y 1 2 x
  | .toThree => decide (0 < x.2) && aligns 3 x 0 2 y
  | .toTwo => decide (0 < y.2) && aligns 3 y 0 2 x
  | .freeUp => residue x 4 3 && aligns 3 x 0 1 y
  | .freeDown => residue y 4 3 && aligns 3 y 0 1 x
  | .binaryDown =>
    let u : Aff := (x.1/243,x.2/243)
    decide (0 < u.2) && aligns 243 u 0 1 x && aligns 27 u 0 1 y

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
    let u : Aff := (x.1/243,x.2/243)
    obtain ⟨ab,eH⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨positive,eK⟩ := Bool.and_eq_true_iff.mp ab
    have eqK : 243*atIndex u t = atIndex x t := by simpa using aligns_sound eK t
    have eqH : 27*atIndex u t = atIndex y t := by simpa using aligns_sound eH t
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
  | '!' => "ba"
  | '#' => "AB"
  | '$' => "!J"
  | '%' => "BB"
  | '&' => "j#"
  | '(' => "$$"
  | ')' => "bb"
  | '*' => "p&"
  | '+' => "B#"
  | ',' => "$!"
  | '-' => "$*"
  | '.' => "#&"
  | '/' => "aJ"
  | '0' => "%#"
  | '1' => "jA"
  | '2' => "%B"
  | '3' => "##"
  | '4' => "b("
  | '5' => "!p"
  | '6' => "-&"
  | '7' => "/,"
  | '8' => "B&"
  | '9' => "%+"
  | ':' => "J)"
  | ';' => "/("
  | '<' => "$b"
  | '=' => "J("
  | '>' => "%%"
  | '?' => "BA"
  | '@' => ",p"
  | 'C' => "!6"
  | 'D' => "(*"
  | 'E' => "%j"
  | 'F' => "5."
  | 'G' => ";b"
  | 'H' => "J*"
  | 'I' => ">p"
  | 'K' => "$)"
  | 'L' => "#7"
  | 'M' => "0B"
  | 'N' => "%&"
  | 'O' => "J4"
  | 'P' => "#+"
  | 'Q' => "21"
  | 'R' => "0A"
  | 'S' => "b,"
  | 'T' => "4*"
  | 'U' => "!!"
  | 'V' => "#."
  | 'W' => "b-"
  | 'X' => "%:"
  | 'Y' => "p)"
  | 'Z' => "&&"
  | '[' => "6."
  | ']' => "B:"
  | '^' => "@3"
  | '_' => "F."
  | '`' => "-+"
  | 'c' => "<!"
  | 'd' => "5H"
  | 'e' => "#8"
  | 'f' => "b!"
  | 'g' => "2:"
  | 'h' => "C&"
  | 'i' => "9j"
  | 'k' => "pj"
  | 'l' => "-L"
  | 'm' => "+&"
  | 'n' => "!)"
  | 'o' => "%G"
  | 'q' => "<-"
  | 'r' => "I)"
  | 's' => "I%"
  | 't' => ",6"
  | 'u' => "+B"
  | 'v' => "B1"
  | 'w' => "-#"
  | 'x' => "@H"
  | 'y' => "%2"
  | 'z' => "#1"
  | '{' => ";("
  | '|' => "$4"
  | '}' => "Mj"
  | '~' => "A="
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
  (Cert.leaf "b")

private def c1 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.leaf "%=!(SDP0.&2Y!f5z")) (Cert.two (Cert.leaf "27@pz") (Cert.two (Cert.two (Cert.leaf "9;TJSFP=-=d&08.j") (Cert.two (Cert.leaf "9=n(x&08.A") (Cert.leaf "i"))) (Cert.leaf "Q")))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "oK(D#088sYK(W0g),hz") (Cert.leaf "27x1")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.leaf "07<tP.BG$k4D#0N2Jk4,_8BG!hN1")))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "%O(()D.NX(l[&H1") (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.leaf "i") (Cert.leaf "9=n(^08#r!S)W80#v")) (Cert.leaf "9;TJS6P=w%.ja(()K`N80=n5pH80=n`.#j"))) (Cert.leaf "27x1")))) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.leaf "/5")) (Cert.two (Cert.leaf "/$k") (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.leaf "/$k"))) (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.leaf "B{|D#0sp%p%p%p4<tP&r(Sh376z")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "07!K(D#08%.jaUC1b") (Cert.leaf "R"))) (Cert.two (Cert.leaf "27^uO5#=nC0eZ%Y") (Cert.two (Cert.two (Cert.two (Cert.leaf "9OS(!_N3X4)b$TV&+#v") (Cert.leaf "i")) (Cert.leaf "9;T3O)b5e+37!f$T3.Xb$TV&+JSCj")) (Cert.leaf "Q")))))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "07!|C.P=wX4)`8&Jb5#01") (Cert.leaf "R")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.two (Cert.leaf "9;T3O)W8+=wX4)`8&Vj") (Cert.two (Cert.leaf "i") (Cert.leaf "9=K4)`8&VA"))) (Cert.leaf "Q")) (Cert.leaf "27^uO53g),SW2&eZ%Y"))) (Cert.leaf "?")) (Cert.leaf "A"))))

private def c2 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "27DLdPsY") (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.leaf "9=!4C.VA") (Cert.leaf "i")) (Cert.leaf "9;T3#],)`=l[Vj")))) (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "07(()W8m3#]D.BG$kWIj")) (Cert.leaf "E"))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.two (Cert.leaf "MG!|^0>*&I453r|!bxZ01") (Cert.leaf "0o!DeuO$kbcT398Z%Y")) (Cert.two (Cert.leaf "}") (Cert.leaf "M=qX(l_&z"))) (Cert.leaf "R"))) (Cert.two (Cert.leaf "27DL_BG!(C.>*sY") (Cert.two (Cert.two (Cert.leaf "9;T3#],)`=-JS6P8.j") (Cert.two (Cert.leaf "i") (Cert.leaf "9=n<tP8.A"))) (Cert.leaf "Q"))))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "%{!<tP.0=n!<^VV=C#AJ,fF82&BOKT.Vjab$p1") (Cert.two (Cert.leaf "E") (Cert.leaf "X<$p1")))))) (Cert.three (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "g(!(,[+L[%7()T.V>X))(!_1b") (Cert.leaf "Q")) (Cert.leaf "27DPBO537n`eZ%Y")) (Cert.two (Cert.leaf "E") (Cert.leaf "%O!(,[+L[%7()T.V%g)4!_1b"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "07!K`BOl[1)")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.leaf "/|w9#XSb^e&z") (Cert.two (Cert.leaf "9=!4C.VA") (Cert.leaf "i")))) (Cert.leaf "B;)`8r"))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "27DL6#~)D.NsY") (Cert.two (Cert.two (Cert.two (Cert.leaf "9=!4C.VA") (Cert.leaf "i")) (Cert.leaf "9;T3#],)`#O)5P8.j")) (Cert.leaf "Q"))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "MOK(!_1)b") (Cert.leaf "}")) (Cert.two (Cert.two (Cert.leaf "0%1") (Cert.leaf "0X(K(!_1)b")) (Cert.leaf "0%7()<5#NL[?J,K`msY"))) (Cert.leaf "R")) (Cert.leaf "E")))) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "%=|^0sp%pBJkbc(qM:,h.1") (Cert.two (Cert.leaf "M:((l_3g4KdI+1") (Cert.leaf "}"))) (Cert.leaf "R")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.two (Cert.leaf "9;T3#],)5P=l_Vj") (Cert.two (Cert.leaf "9=!4!_VA") (Cert.leaf "i"))) (Cert.leaf "Q")) (Cert.leaf "27DJS6PsY"))))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.leaf "%=|^0sY!KW8+>j(ctV%g))(DL[.1b")) (Cert.two (Cert.leaf "27DPBO5:W8+sY") (Cert.two (Cert.leaf "Q") (Cert.two (Cert.leaf "9;T3#],)d2Jk") (Cert.two (Cert.leaf "i") (Cert.leaf "9=!4!_VA")))))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "Q") (Cert.leaf "2=<<qN8uO$kW9](bxZ&2Jk")) (Cert.leaf "27DL[BGKD.>*sY")) (Cert.two (Cert.leaf "E") (Cert.leaf "%=|^0sp%Y!(C.BGKD.>&](bxZ&91"))) (Cert.leaf "?")))))

private def c3 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "%=(,_++LKW8+8AJ,fb<^.%97UU!FZ&1b") (Cert.leaf "MG|bC+N&+],K@V%.~f)W82&1")) (Cert.leaf "R")) (Cert.leaf "E")) (Cert.leaf "%{!h#2~bxZ1"))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "%7(bC+2~b@p.&1") (Cert.two (Cert.leaf "X!DA") (Cert.leaf "E"))))) (Cert.two (Cert.two (Cert.two (Cert.leaf "%{UF&#2~bxZ1") (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.leaf "MG|fF+N&+],K@V%.ja(@p.01") (Cert.two (Cert.leaf "M:((5p.01") (Cert.leaf "}"))) (Cert.leaf "R")))) (Cert.leaf "?")) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "M:((530#E(n)!De&3g),b5#2&1")) (Cert.two (Cert.leaf "%OUDPP2JpAJ,!cKW8+N+LKW8+8&1b") (Cert.two (Cert.leaf "0%1") (Cert.leaf "0X(!(<5#0mIjbK<qN8#>:)Sb5#2&1")))) (Cert.leaf "R"))) (Cert.two (Cert.leaf "27D=530E(K,de&#AJ,W2&sY") (Cert.two (Cert.two (Cert.leaf "g(UDPP?J,cKW8+NB=<5pPZg)(<^3++XScF+++~)$kftV1b") (Cert.two (Cert.two (Cert.two (Cert.leaf "9XSUDP3>:)S(<d+Z+P1") (Cert.leaf "9%1")) (Cert.two (Cert.two (Cert.leaf "92Jk") (Cert.leaf "92j)b")) (Cert.leaf "9Ib"))) (Cert.two (Cert.two (Cert.leaf "9],UDP3g),(<d+Z+Pv") (Cert.leaf "g(UDPP881")) (Cert.leaf "9v")))) (Cert.leaf "Q")))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "2O<<tPN+2Jkbc4x&0yj)(cWy&+8&1)") (Cert.two (Cert.leaf "9%1") (Cert.leaf "9XSU^+3>:(!@:b5e+0=nK5PN.3L!bK`IjSW2&P1"))) (Cert.two (Cert.leaf "9v") (Cert.leaf "9],U^+32O!@:b5e+0=nK5PN.3~*L_A"))) (Cert.two (Cert.leaf "9JSU^+3BGUUW2HZ+#v") (Cert.leaf "i"))) (Cert.leaf "Q")) (Cert.leaf "27D=d&0sY")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.two (Cert.leaf "M:((530#E(n)!^8&3g),W2&1") (Cert.leaf "}")) (Cert.two (Cert.two (Cert.leaf "0X(!(<5#0mIjbK<qN8#>:)SW2&1") (Cert.leaf "0%1")) (Cert.leaf "0o!DL[Bj(,h#2&1"))))))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "0;4)$TVe3](k(C.01")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.leaf "9;T#O)$TV#BjDL[0Ln`ej") (Cert.leaf "2O(,[++rc4^0N&ja!bKWv"))) (Cert.leaf "27D=530NJSK!x&+8&>7,bC8sp%Y")))))) (Cert.three (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "%=(,[+],K`+ZX)5A") (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.leaf "2=!()`8uOwg)()`8ZX)b5A")) (Cert.leaf "27D#]()`8&>7,fF8r5A"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "2Gch%Jp1") (Cert.two (Cert.leaf "2=!()`8uOwg)()`8ZX)b$p1") (Cert.leaf "Q"))) (Cert.two (Cert.leaf "%=(,[u=<d+ZX)$p1") (Cert.leaf "E"))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.leaf "%=(,[u=<d+ZX)$p1")) (Cert.two (Cert.leaf "27D=l_.>7,fF8r$p1") (Cert.two (Cert.leaf "Q") (Cert.leaf "2=!()5P8uOwg)()`8ZX)b$p1"))))) (Cert.leaf "A"))))

private def c4 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "B{<5#0+3O)bC>&#JSbxZNr") (Cert.two (Cert.leaf "Q") (Cert.two (Cert.leaf "9G^#O)bqN&+3BGUCZ+=5p#j") (Cert.two (Cert.leaf "i") (Cert.two (Cert.leaf "9#A") (Cert.two (Cert.two (Cert.leaf "9#Bj") (Cert.two (Cert.leaf "9LnK(w%083>:)4))T.&3v") (Cert.leaf "9LnK(w%083Ij4f)cDe8.A"))) (Cert.leaf "B{<5#0+3e&JbK<,b^e.=C.81"))))))) (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "0;4)!Dee3]())-8P1")) (Cert.leaf "E"))))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.leaf "i") (Cert.leaf "9JSUt3+#v")) (Cert.leaf "9G^3]()S6#N3BGUCZ+=dj"))) (Cert.leaf "/q0r")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.two (Cert.leaf "}") (Cert.two (Cert.leaf "0+A") (Cert.leaf "0+7|b<5#N+%.r(S)fh8j"))) (Cert.two (Cert.leaf "0o!DeuO-=nfFy&8Z%Y") (Cert.two (Cert.leaf "0%1") (Cert.leaf "0X44(530P8&Jb$kbU!t3+1")))) (Cert.leaf "R")))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "M7,F#OW0XSh#j") (Cert.two (Cert.leaf "M=<5#XSh#j") (Cert.leaf "}"))) (Cert.leaf "R")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.two (Cert.leaf "9G^3]()SF#N3BGUCZ+=dj") (Cert.two (Cert.two (Cert.leaf "9#A") (Cert.leaf "9LKSh#j")) (Cert.leaf "i"))) (Cert.leaf "Q")) (Cert.leaf "B{q0+3O)bC>&#JSbxZNr"))) (Cert.leaf "?")))) (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "i") (Cert.two (Cert.leaf "9#A") (Cert.two (Cert.two (Cert.two (Cert.leaf "o!Wy&m+LFz") (Cert.two (Cert.leaf "9P=5:b<qN8j") (Cert.leaf "9Pj"))) (Cert.leaf "9#Bj")) (Cert.leaf "o!Wy&mBO!cd3yZ1")))) (Cert.two (Cert.leaf "o!Wy&m1b") (Cert.two (Cert.leaf "9v") (Cert.two (Cert.leaf "o!Wy&mz") (Cert.two (Cert.leaf "9+j") (Cert.leaf "9+=l_A")))))) (Cert.leaf "Q")) (Cert.leaf "o!WI8r")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.leaf "M7,5p3+1") (Cert.two (Cert.leaf "M=<5#0+JS!,FJb<CmN1") (Cert.leaf "}"))))))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "07<,h3+1")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "g($T3P?J,c5p3#yZJb<U<,h3+#v") (Cert.leaf "9#BGU!,b5#2&+.+],d#v")) (Cert.leaf "9#A")) (Cert.leaf "i")) (Cert.leaf "9G@#JSh376#j"))) (Cert.leaf "2G!((530.+]t#I4U))-83~(!^++3#r$kfb^#sY"))))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.leaf "M7,dP1") (Cert.two (Cert.leaf "}") (Cert.two (Cert.leaf "0+A") (Cert.leaf "%O<^3+2&JS!cd3>&E4fftVj")))) (Cert.leaf "R"))) (Cert.two (Cert.leaf "B7W2&r") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "9v") (Cert.two (Cert.two (Cert.leaf "9+j") (Cert.leaf "9+=l_A")) (Cert.leaf "g(<^3+881"))) (Cert.leaf "g(<^3+?J,cF++g4nbx&Vj")) (Cert.two (Cert.leaf "i") (Cert.two (Cert.two (Cert.leaf "g(<^3+?J,cd3yZ1") (Cert.leaf "g(<^3+?J,cd3yZ=!<Kfh8P#v")) (Cert.leaf "9#A")))) (Cert.leaf "Q")))) (Cert.leaf "?")) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "B;4l[&Bp") (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.leaf "Xn)")) (Cert.leaf "o|539sY!|l_&BYb"))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "o|w9sY!|l[&BYb") (Cert.two (Cert.leaf "E") (Cert.leaf "Xn)")))))))

private def c5 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "27()(53%0.1!K(,_8PBO5:T.3sY") (Cert.two (Cert.leaf "2=cx&mj") (Cert.leaf "Q"))) (Cert.two (Cert.two (Cert.leaf "07Cj") (Cert.leaf "R")) (Cert.leaf "E"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.leaf "{(l[3+=5pH.+7(DL[3#]x1")) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "Q") (Cert.leaf "2=c^8uO$kbqNM:,h.j")) (Cert.leaf "27()(w%0.1!K(,[8#]@VBG-M:,h.j")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "07Cj") (Cert.leaf "R"))))) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "07!Fj") (Cert.leaf "R"))) (Cert.two (Cert.two (Cert.two (Cert.leaf ">1") (Cert.leaf ">Jk")) (Cert.leaf "yp")) (Cert.two (Cert.two (Cert.leaf "9G@p.j") (Cert.two (Cert.two (Cert.leaf "9#A") (Cert.two (Cert.leaf "2=cDe++#~)(!_&mJb<U!Fj") (Cert.leaf "2=cDe++.BGnbCs.1"))) (Cert.leaf "i"))) (Cert.leaf "Q")))))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "07!Fj") (Cert.leaf "R")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "2=cDL_8BG!hN&j") (Cert.leaf "Q")) (Cert.leaf "2G<UDP&8]D.>7,bUW2H8sp%Y"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "27,)`=l[3sY") (Cert.two (Cert.leaf "Q") (Cert.leaf "2=cDL[8yj)(qX(l[&.j"))) (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "07!Fj")) (Cert.leaf "E"))) (Cert.leaf "?")))) (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "%O!C1") (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.leaf "g(!C1")) (Cert.two (Cert.leaf "27(4q0+spLUKn`&y&.&2Y!WIA") (Cert.leaf "yp"))))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf ";,[u7t3>GcSFe&sp(<dmj") (Cert.two (Cert.leaf "%=!t3>j4<dmj") (Cert.leaf "E"))))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "9Gx&j") (Cert.two (Cert.leaf "2O!,F3yj)(<5#0+8LK$YCN&j") (Cert.leaf "i"))) (Cert.leaf "Q")) (Cert.two (Cert.leaf "yp") (Cert.two (Cert.leaf ">Jk") (Cert.leaf ">1")))) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.leaf "07Cj")))) (Cert.leaf "?")) (Cert.leaf "A"))))

private def c6 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "R") (Cert.two (Cert.leaf "07U(q0m8#rK(!,he&j") (Cert.two (Cert.leaf "07U(q0m8#g),)!h++1") (Cert.two (Cert.leaf "0%O<5pP1") (Cert.leaf "0%1"))))) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.leaf "2O<|W00spBj4K)T.&3B7,he&j")) (Cert.leaf "2G!,F3~*#sY"))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "B7(C.N%7,b^#?J,q0JSh37[.j") (Cert.two (Cert.two (Cert.leaf "0;4)qNe3]D.BG5pP1") (Cert.leaf "R")) (Cert.leaf "E")))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.leaf "MG!chN+1") (Cert.two (Cert.leaf "}") (Cert.leaf "M=<5pP1"))))) (Cert.leaf "oKD.>&](bx&1b"))))) (Cert.three (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.two (Cert.leaf "M=<d+1") (Cert.leaf "}")) (Cert.leaf "M7tJbqN+1")))) (Cert.two (Cert.leaf "/!DPr") (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.leaf "9OSbqNN=KW8mVA") (Cert.leaf "i")) (Cert.leaf "9G^#O)fDe&+=KW8mVj"))))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.leaf "o!(C.>&](T3#g),)`=l[3AJxj") (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.two (Cert.leaf "M7t#=|5393#r-Bj(b<ch%H+1") (Cert.leaf "0o<ch%H+1")) (Cert.two (Cert.leaf "}") (Cert.leaf "M=<d+1"))) (Cert.leaf "R")))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "M=<d+1")) (Cert.two (Cert.leaf "0o<ch%H+1") (Cert.leaf "X!((D#0V&8BGU,!F&em1"))) (Cert.leaf "R")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "i") (Cert.leaf "9JS!<C++#v")) (Cert.leaf "9G^3],4UF&#NOS6P&Vj")) (Cert.leaf "Q")) (Cert.leaf "27,)(D#08#X4)t#%0.1UT3u=c)qN..&%Y")))) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "B;)D.%~(K`80JS!K`+.3~kbx&j") (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "M=<d+1")) (Cert.leaf "M7t37!T3mI(<d+1"))))))) (Cert.two (Cert.two (Cert.leaf "B7((D#0VEf4UCZ.NB7(S6P&u=<$kW>*L_j") (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.two (Cert.leaf "M:,K`+1") (Cert.leaf "}")) (Cert.leaf "M7t37!b^P&r,K`+1")) (Cert.leaf "R"))) (Cert.two (Cert.two (Cert.leaf "B7((^0VNJS!,F3+8=K@VNXS!,!F&eIBJkbK`IA") (Cert.leaf "yp")) (Cert.two (Cert.two (Cert.leaf "gb|w9+~)n!De.>:)(C.j") (Cert.two (Cert.leaf "gb|w9m=!<C]qNL[j") (Cert.leaf "gb|w9m1b"))) (Cert.leaf "Q")))) (Cert.leaf "?")))))

private def c7 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf ">Jk") (Cert.leaf ">1")) (Cert.leaf "yp")) (Cert.two (Cert.leaf "2OchE)b") (Cert.leaf "Q"))) (Cert.two (Cert.leaf "%=chE)b") (Cert.leaf "E")))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.leaf "0;4)`83]@Yb"))) (Cert.leaf "o-X(l[1)")))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "0;4)5P83]@Yb")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.leaf ";^0#X4)!^8e&z") (Cert.two (Cert.leaf "i") (Cert.two (Cert.leaf "9#A") (Cert.leaf "9Ln!T3N#v"))))) (Cert.leaf "o-0+7!c)`&3uOd&2G<d+sp%Y"))) (Cert.leaf "?")) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.two (Cert.leaf "9#G,!F&3v") (Cert.leaf "9#A")) (Cert.leaf "i")) (Cert.leaf "9;4kW2Hj"))) (Cert.two (Cert.leaf "o5#;T3PNL6#~)()T.3#g)D.&2pA") (Cert.leaf "yp"))) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "07UW2Hj") (Cert.leaf "R")))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "07(DL_3#]xj") (Cert.leaf "R")) (Cert.leaf "E")) (Cert.leaf "od+j"))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "o5#MOKS6#N.&2Y") (Cert.two (Cert.leaf "Q") (Cert.two (Cert.leaf "9;T=l_3=KdIBHj") (Cert.two (Cert.leaf "9O(KdIBHj") (Cert.leaf "i"))))) (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "07(DL_3#]xj")) (Cert.leaf "E")))))) (Cert.three (Cert.two (Cert.two (Cert.two (Cert.leaf "o-M:,h#j") (Cert.two (Cert.two (Cert.leaf "R") (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "M:,-j")) (Cert.two (Cert.leaf "0o!^8](bC+M:,!F&z") (Cert.leaf "07(D#%.>:)f,KW8+83]xj")))) (Cert.leaf "E"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.leaf "/!$p1")) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "o-M:,h#j") (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.leaf "07(DL[3#]xj"))))) (Cert.leaf "A"))))

private def c8 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "B;*=w%=!DP+#]()`8AJ,fbd8&#j") (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.leaf "9;T=53%.]ccF+8=!bC82&=KT.VVj") (Cert.two (Cert.leaf "9JS(,bC82&=KT.VVA") (Cert.leaf "i")))) (Cert.leaf "B;*#r"))))) (Cert.two (Cert.two (Cert.leaf "B;*#B7,hej") (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.leaf "{4w9#JSb^e3O*3O)W8+=wX4)`8&Jbd+=l[#j"))) (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.leaf "B7pJk")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "B7p37(,DP+.&%JkbKT.#j") (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "07(x&0.BG$pAJ,!F&#N1") (Cert.leaf "R")))))) (Cert.two (Cert.two (Cert.two (Cert.leaf "B7p3%{Ux&88BjDej") (Cert.two (Cert.two (Cert.leaf "07(x&0#~)fDe&+1") (Cert.leaf "R")) (Cert.leaf "E"))) (Cert.leaf "?")) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "B;*L6#j") (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.leaf "B;*LF#j")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.leaf "B;*L6#j")))))

private def c9 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "%O(DL_3+G,fh2p%*#j") (Cert.leaf "E")) (Cert.two (Cert.two (Cert.two (Cert.leaf "9;T3#]()(d&2&#O)!Dee.j") (Cert.two (Cert.leaf "9=Kb@VVA") (Cert.leaf "i"))) (Cert.leaf "Q")) (Cert.leaf "o!(q0m#r(D=5308&ja,)W8MOn5P.&2Y"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "yp") (Cert.two (Cert.leaf ">1") (Cert.leaf ">Jk"))) (Cert.two (Cert.leaf "Q") (Cert.leaf "2Oc$T3.]$TV#yj))D#j"))) (Cert.two (Cert.leaf "%=c$T3.]$TV#>j)T#j") (Cert.leaf "E"))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "M=qXSF#N1")) (Cert.leaf "M7,KT.38#GtP&I(qXSF#N1")) (Cert.leaf "R"))) (Cert.two (Cert.two (Cert.two (Cert.leaf ">Jk") (Cert.leaf ">1")) (Cert.leaf "yp")) (Cert.two (Cert.two (Cert.two (Cert.leaf "i") (Cert.leaf "9=Kb@VVA")) (Cert.leaf "/!(D#%.N=53X(KUF&m+81")) (Cert.leaf "Q"))))) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "B{!DP+#O)`8VJb<,S)`V+L[Jfft3j") (Cert.leaf "yp")) (Cert.two (Cert.two (Cert.leaf "9;T=wX4)`8&3#~)T.Vj") (Cert.two (Cert.leaf "i") (Cert.leaf "9=KT.VA"))) (Cert.leaf "Q"))) (Cert.two (Cert.two (Cert.leaf "07(D#X4)`8&Jb5#0.BG-M:,hz") (Cert.leaf "R")) (Cert.leaf "E"))))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "i") (Cert.leaf "9=KT.VA")) (Cert.two (Cert.leaf "9;T=w%.+Ln)5e3~)T.Vj") (Cert.two (Cert.leaf "9BOKT.Vj") (Cert.leaf "9v")))) (Cert.leaf "Q")) (Cert.leaf "2;4,[8uO5p.%7^uOK)W8&+sp%Y")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.leaf "MGUt38#GtP&I(qM:,hz") (Cert.two (Cert.leaf "M=qM:,hz") (Cert.leaf "}")))))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "B{!^++#O)`8#JSfWI0JSUCZ&3j") (Cert.leaf "?")))) (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "Q") (Cert.leaf "gb$T3j")) (Cert.leaf "2;4,_8uO5p.%7x&8j")) (Cert.two (Cert.leaf "E") (Cert.leaf "X$T3j")))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.leaf "/$T3#BG<^.u=qXS6#NZB7x&8j"))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.leaf "%O(D=53083~)b@VVja(UCZ#j")) (Cert.two (Cert.leaf "2;4,_8uO5p.%7@p.8j") (Cert.two (Cert.leaf "Q") (Cert.leaf "2O<$TVuOKbqN&+ZB7@p.8j")))) (Cert.leaf "?")) (Cert.leaf "A"))))

private def c10 : Cert :=
  (Cert.leaf "a)")

private def c11 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.two (Cert.two (Cert.leaf "a((w0#~)bqN&m1") (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.leaf "a((w0.?Jtz")))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "B{KD.NX(l[&Hj") (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "o!(,DP+.+],F#rU)D.+o!^8](bC+M:,!F&.1") (Cert.two (Cert.leaf "X(((D#033Bj(4)b@V3VBj$kf-j") (Cert.leaf "E")))) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "0+7(,fdV1b") (Cert.leaf "0+A")) (Cert.leaf "}")) (Cert.two (Cert.two (Cert.two (Cert.leaf "0X(-=w0+I(<UfbUW2H8&z") (Cert.leaf "007U!f$T3.Xb$TV1b")) (Cert.leaf "0%1")) (Cert.leaf "MGUDP&+],!W9Z2Y"))) (Cert.leaf "R")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "9JS!K(D#08%.Jf,Kt#>Z8Bj,!C1") (Cert.leaf "i")) (Cert.leaf "97!C1")) (Cert.leaf "Q")) (Cert.leaf "2G!(4539.+]t#r!K(D#08ESbch%H%AJ,C1b"))))) (Cert.two (Cert.leaf ";C#j") (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "Q") (Cert.leaf "g4(C.+>:4<dm1")) (Cert.two (Cert.leaf "/4D#02HBGU()W8mNLnD.+8&1b") (Cert.leaf "yp"))) (Cert.two (Cert.leaf "E") (Cert.leaf "X((C.+g(<dm1"))) (Cert.leaf "?")))) (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "MOwg(<KdIe1")) (Cert.leaf "MGUx&v")) (Cert.leaf "R"))) (Cert.leaf "o!F+o!DL_8BG!hN&1"))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.leaf "{DL[3+=5pH#j")) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "yp") (Cert.two (Cert.leaf ">1") (Cert.leaf ">Jk"))) (Cert.two (Cert.leaf "Q") (Cert.two (Cert.leaf "97UF1") (Cert.two (Cert.leaf "i") (Cert.two (Cert.leaf "9#A") (Cert.two (Cert.leaf "oC+>.Jf,UF1") (Cert.leaf "oC+>.1"))))))) (Cert.two (Cert.two (Cert.leaf "R") (Cert.two (Cert.leaf "B7q0P&1") (Cert.two (Cert.leaf "}") (Cert.two (Cert.leaf "B7q0P&z") (Cert.leaf "0+A"))))) (Cert.leaf "E"))) (Cert.leaf "?")) (Cert.leaf "A"))))

private def c12 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.leaf "MG!<<CmN#B7,he1") (Cert.two (Cert.leaf "M:,!^+#B7,he1") (Cert.leaf "}"))) (Cert.leaf "R"))) (Cert.two (Cert.leaf "o<tPNB=<5pPZ2Y") (Cert.two (Cert.two (Cert.two (Cert.leaf "o<tPNm1b") (Cert.two (Cert.leaf "9v") (Cert.leaf "9B=c),F#9&>j)bU!^+.j"))) (Cert.two (Cert.leaf "2OcWI?=T3P+JScF++8LKn)-8.1") (Cert.leaf "i"))) (Cert.leaf "Q")))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "B7!DP=530Nr(,_81") (Cert.leaf "9#A")) (Cert.leaf "i")) (Cert.two (Cert.two (Cert.leaf "9B=c)t#2H.j") (Cert.leaf "9v")) (Cert.leaf "B7!DPP%~SSbd8+Nm1b"))) (Cert.leaf "Q")) (Cert.leaf "%{C.u=<5pPZ2Y")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.leaf "B7!DPP&1") (Cert.leaf "%O!W2~b^3+8AJ,fftV1")))))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "R") (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "MO$k(Cz")) (Cert.leaf "MG|W0XS!F&.E(Cz"))) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.leaf "i") (Cert.leaf "9O4)$TVe3XT.A")) (Cert.leaf "97!<,h3+.j"))) (Cert.leaf "%{C.u=<5pPZ2Y")))))) (Cert.three (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "07Ut3+=d1")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.two (Cert.leaf "9v") (Cert.two (Cert.leaf "%{!_+mz") (Cert.two (Cert.leaf "9+=K)-8Pv") (Cert.leaf "9+j")))) (Cert.leaf "%{!_+m1b")) (Cert.two (Cert.leaf "i") (Cert.two (Cert.leaf "9Ln!-1") (Cert.leaf "9#A"))))) (Cert.leaf "%{!_u=<d+Z2Y"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "%{!_u=<d+Z2Y") (Cert.two (Cert.two (Cert.two (Cert.leaf "i") (Cert.two (Cert.leaf "9#A") (Cert.leaf "9Ln!5z"))) (Cert.two (Cert.leaf "%{!_+m1b") (Cert.two (Cert.leaf "9v") (Cert.two (Cert.leaf "%{!_+m#=!b|n5P.&%g))T.1") (Cert.leaf "%{!_+mz"))))) (Cert.leaf "Q"))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "MO-=5pz")) (Cert.leaf "MG|bdmN=5pz")) (Cert.leaf "R")) (Cert.leaf "E"))) (Cert.leaf "?"))) (Cert.leaf "a(p1")) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf "%{C.u=<dm~b|539sY!|l_&BpBJk") (Cert.two (Cert.leaf "%=<|539sY!|l_&BpBJk") (Cert.leaf "E"))))) (Cert.two (Cert.two (Cert.two (Cert.leaf "%{C.+],K`BOl[&BY") (Cert.two (Cert.leaf "E") (Cert.leaf "%O|l[&BY"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "0%1") (Cert.leaf "0%O<KT..z")) (Cert.two (Cert.leaf "MG|W00spBj4K)T.&3B7,he1") (Cert.leaf "0I"))) (Cert.two (Cert.leaf "}") (Cert.leaf "M=<KT..z"))) (Cert.leaf "R")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.two (Cert.leaf "2=<cq%.8++LKfbC8#r$k") (Cert.leaf "2=<cq%.8++JScF++8JS,fF8r$k")) (Cert.leaf "Q")) (Cert.leaf "27()5P8uOwg)()`8Z%Y"))) (Cert.leaf "?")))))

private def c13 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf ";$T3P=5#=n`...1b") (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.leaf "9=n`.A") (Cert.leaf "i")) (Cert.leaf "9;4)fDe&+3AJ,)`.j")))) (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "0G,bqNN=KW8m3~*LKW8+81")) (Cert.leaf "E")))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.leaf "/b$k")) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "%=c(C.>*g4d1") (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "2Oc(C.>*>:)(d1") (Cert.leaf "Q")) (Cert.two (Cert.leaf "yp") (Cert.two (Cert.leaf ">1") (Cert.leaf ">Jk"))))) (Cert.leaf "?")) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "%;4^0sp%Y!(C.o!t3~*=l[.1") (Cert.leaf "2G<<5#N8uOwg4K!FN8Z%Y")) (Cert.two (Cert.leaf "E") (Cert.leaf "%O!(C.Ng4-=l[.1"))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "07!(,[+#O4!_e#~*=l_z")) (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "9Ib") (Cert.two (Cert.leaf "92Jk") (Cert.leaf "92j)b"))) (Cert.leaf "%;4^0sp%*B7tJb<5#Nm1b")) (Cert.two (Cert.leaf "9v") (Cert.leaf "9BOn5P.j"))) (Cert.two (Cert.leaf "9=n5P.A") (Cert.leaf "i")))) (Cert.leaf "2G<qN8uOwg4K!FN8Z%Y")))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.leaf "BG,((w0.ZrUFj")))) (Cert.three (Cert.two (Cert.two (Cert.two (Cert.leaf "B7(,[+L[%7()T.3~*L_1") (Cert.two (Cert.two (Cert.two (Cert.leaf "M7,!T3muOKbC>*=l[z") (Cert.leaf "B7(,[+P&Jb<K5Pg4l_1")) (Cert.leaf "R")) (Cert.leaf "E"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.leaf "%OKD.Ng4l[1")) (Cert.two (Cert.two (Cert.leaf "yp") (Cert.two (Cert.leaf ">1") (Cert.leaf ">Jk"))) (Cert.two (Cert.leaf "Q") (Cert.leaf "g(KD.N>:)(l[1")))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "Q") (Cert.leaf "%;4DL_.]`>:)(l[1")) (Cert.leaf "%;4DL_.+],!T3+Z2Y")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.leaf "07!|D#0I.ja<^3rK4l[1") (Cert.leaf "M7,!b^P&uOKbC>j)(C.1")) (Cert.leaf "R"))))) (Cert.leaf "A"))))

private def c14 : Cert :=
  (Cert.three (Cert.leaf "anb") (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.leaf ";-=w08~)t#>=!,fF8r-81") (Cert.leaf ";w%=!DP+=$YK`N+8AJ,fbd81"))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.leaf ";l6z")) (Cert.two (Cert.two (Cert.two (Cert.leaf "%7,h#v") (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.two (Cert.leaf ";530NB7,F3BGU!W2H&N&1") (Cert.two (Cert.leaf "0I") (Cert.two (Cert.leaf "0Q") (Cert.leaf "02Jk")))) (Cert.two (Cert.leaf "}") (Cert.leaf ";530NJSK!^8P&Jf,,h#v")))))) (Cert.leaf "?")) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "B75z") (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.leaf "B7-1")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.leaf "B7-1")))))

private def c15 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.leaf "M7,K5PBOl_&BYb") (Cert.two (Cert.leaf "}") (Cert.leaf "MO5pA"))))) (Cert.leaf "o!C1b")) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "Q") (Cert.leaf "2=!DL6#~)D.N>X))(l[1)b")) (Cert.leaf "27()CN8B;4D#0spBJkf(C.sY")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "MO5pA")) (Cert.leaf "M{UbxZ2p%pA")) (Cert.leaf "R")))) (Cert.leaf "?"))) (Cert.two (Cert.leaf ";!((D#03~)S6#N.&2YK`X(l[1") (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "a(((w03O)bqN&+V~b|fF+N&+],K@V%.ja(@p.%.1") (Cert.two (Cert.leaf "yp") (Cert.two (Cert.leaf ">1") (Cert.leaf ">Jk")))) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.leaf "0;4)@VN=-JS6P8#AJ@Jp1")))))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "BGtP&r") (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.leaf "9=n!WI1") (Cert.leaf "i")) (Cert.two (Cert.two (Cert.leaf "9BOn!WI1") (Cert.leaf "9v")) (Cert.two (Cert.leaf "9%7,4)!FNm82GcfF8&8&j") (Cert.two (Cert.leaf "9%1") (Cert.leaf "9X(n!WI1"))))))) (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "07!<qN+=w%.Jf,KW8+8#AJ@Jp1")) (Cert.leaf "E"))) (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "0;4)D.N=l[3AJ@Jp1") (Cert.leaf "R"))) (Cert.two (Cert.two (Cert.leaf "2G!()`8Bj(4w9.8r((b$Y`NZ2pA") (Cert.leaf "yp")) (Cert.two (Cert.leaf "2=!DL_yj))q%1") (Cert.leaf "Q")))) (Cert.leaf "?")))) (Cert.three (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "o!(^%.#rCr") (Cert.two (Cert.two (Cert.two (Cert.leaf "9JSUW9.A") (Cert.leaf "i")) (Cert.two (Cert.two (Cert.leaf "9v") (Cert.leaf "9],UW9.j")) (Cert.two (Cert.two (Cert.leaf "9XSUW9.j") (Cert.leaf "9%1")) (Cert.leaf "9o<<UW2Hm82GcfF8&8&j")))) (Cert.leaf "Q"))) (Cert.two (Cert.two (Cert.two (Cert.two (Cert.leaf "MO5Jp1") (Cert.leaf "}")) (Cert.leaf "%=!,t32j(<5#0m3AJ,)fhv")) (Cert.leaf "R")) (Cert.leaf "E")))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.two (Cert.leaf "}") (Cert.leaf "MO5Jp1")) (Cert.two (Cert.leaf "0o<cq%.8?J,c)D.83%=!x&8&z") (Cert.two (Cert.leaf "0X(5Jp1") (Cert.leaf "0%1")))))) (Cert.two (Cert.leaf "o!(D#%.#rCr") (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.leaf "i") (Cert.leaf "9JS(DL_3#Xb@VA")) (Cert.two (Cert.two (Cert.leaf "9o<<UW2H+~)dI+.j") (Cert.two (Cert.leaf "9%1") (Cert.leaf "9XS(DL_3#>:)b@Vj"))) (Cert.two (Cert.leaf "9v") (Cert.leaf "9],(DL_3#g)@Vj"))))))))) (Cert.two (Cert.two (Cert.two (Cert.leaf "B;4(w0PBO5:bqN&+sp%Yn$p1") (Cert.leaf "o!(D#%.#rC%7DL[BGKD.>&](bxZ&2Jp1")) (Cert.leaf "?")) (Cert.leaf "A"))))

private def c16 : Cert :=
  (Cert.three (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.leaf "a(D#%.1") (Cert.two (Cert.two (Cert.leaf "a(D#%.z") (Cert.leaf "R")) (Cert.leaf "E"))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "R") (Cert.two (Cert.leaf "B{530#O)!^8e3]())-8P&1") (Cert.two (Cert.two (Cert.leaf "0+A") (Cert.leaf "0+7!<KCN&+uOl[j")) (Cert.leaf "}"))))) (Cert.two (Cert.leaf "B{530#O)!^8e#~))-8#],W2Zr") (Cert.two (Cert.leaf "Q") (Cert.two (Cert.leaf "9;4)W8+=wX4)`8&Jb5#0.j") (Cert.two (Cert.leaf "9JS(D#X4)`8&Jb5#0.A") (Cert.leaf "i"))))))) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "Q") (Cert.two (Cert.two (Cert.leaf "9=nKD.2&.A") (Cert.leaf "i")) (Cert.leaf "9;4)b5e+3AJ,)KD.2&.j"))) (Cert.leaf "B{d&%.r")) (Cert.two (Cert.leaf "E") (Cert.two (Cert.leaf "0G,(!_N3]()b$TV&+JSC1") (Cert.leaf "R"))))))) (Cert.three (Cert.two (Cert.two (Cert.leaf "B{l_#=KD.NX(l[&Jp1") (Cert.leaf "?")) (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.two (Cert.leaf "X@A") (Cert.leaf "E")) (Cert.two (Cert.two (Cert.leaf "gb@A") (Cert.leaf "Q")) (Cert.two (Cert.leaf "yp") (Cert.leaf "B{l[3uj,()(C.&BpA")))) (Cert.leaf "?"))) (Cert.two (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "yp") (Cert.two (Cert.leaf ">Jk") (Cert.leaf ">1"))) (Cert.two (Cert.leaf "Q") (Cert.leaf "g4p1"))) (Cert.two (Cert.leaf "X(p1") (Cert.leaf "E")))) (Cert.leaf "A"))) (Cert.three (Cert.two (Cert.leaf "A") (Cert.two (Cert.leaf "?") (Cert.two (Cert.two (Cert.two (Cert.leaf "R") (Cert.leaf "0{KK`N80=n5pH80=n`.z")) (Cert.leaf "E")) (Cert.leaf "o<^.u=qXS6#NZB7x&v")))) (Cert.two (Cert.leaf "/TA") (Cert.leaf "A")) (Cert.two (Cert.leaf "A") (Cert.two (Cert.two (Cert.leaf "o$TVuOKbqN&+ZB7@p.v") (Cert.two (Cert.leaf "E") (Cert.leaf "%=<|C.#2&+=l5pp.v"))) (Cert.leaf "?")))))

set_option Elab.async false

include hb in
private theorem P0_ok : Descent P 3 3 :=
  check_sound hp hb c0 3 3 (by decide +kernel)

include hb in
private theorem P1_ok : Descent P 27 4 :=
  check_sound hp hb c1 27 4 (by decide +kernel)

include hb in
private theorem P2_ok : Descent P 27 13 :=
  check_sound hp hb c2 27 13 (by decide +kernel)

include hb in
private theorem P3_ok : Descent P 27 22 :=
  check_sound hp hb c3 27 22 (by decide +kernel)

include hb in
private theorem P4_ok : Descent P 27 7 :=
  check_sound hp hb c4 27 7 (by decide +kernel)

include hb in
private theorem P5_ok : Descent P 27 16 :=
  check_sound hp hb c5 27 16 (by decide +kernel)

include hb in
private theorem P6_ok : Descent P 27 25 :=
  check_sound hp hb c6 27 25 (by decide +kernel)

include hb in
private theorem P7_ok : Descent P 27 10 :=
  check_sound hp hb c7 27 10 (by decide +kernel)

include hb in
private theorem P8_ok : Descent P 27 19 :=
  check_sound hp hb c8 27 19 (by decide +kernel)

include hb in
private theorem P9_ok : Descent P 27 28 :=
  check_sound hp hb c9 27 28 (by decide +kernel)

include hb in
private theorem P10_ok : Descent P 9 5 :=
  check_sound hp hb c10 9 5 (by decide +kernel)

include hb in
private theorem P11_ok : Descent P 27 8 :=
  check_sound hp hb c11 27 8 (by decide +kernel)

include hb in
private theorem P12_ok : Descent P 27 17 :=
  check_sound hp hb c12 27 17 (by decide +kernel)

include hb in
private theorem P13_ok : Descent P 27 26 :=
  check_sound hp hb c13 27 26 (by decide +kernel)

include hb in
private theorem P14_ok : Descent P 27 11 :=
  check_sound hp hb c14 27 11 (by decide +kernel)

include hb in
private theorem P15_ok : Descent P 27 20 :=
  check_sound hp hb c15 27 20 (by decide +kernel)

include hb in
private theorem P16_ok : Descent P 27 29 :=
  check_sound hp hb c16 27 29 (by decide +kernel)

include hb in
private theorem root_sound : Descent P 1 3 :=
  (splitThree (P0_ok hp hb) (splitThree (splitThree (P1_ok hp hb) (P2_ok hp hb) (P3_ok hp hb)) (splitThree (P4_ok hp hb) (P5_ok hp hb) (P6_ok hp hb)) (splitThree (P7_ok hp hb) (P8_ok hp hb) (P9_ok hp hb))) (splitThree (P10_ok hp hb) (splitThree (P11_ok hp hb) (P12_ok hp hb) (P13_ok hp hb)) (splitThree (P14_ok hp hb) (P15_ok hp hb) (P16_ok hp hb))))

include hb in
/-- **Height 3 suffices.** A shortcut-invariant label with `P 1` and the ternary comparison at height 3
holds at every positive integer. -/
theorem label_of_ternary (h1 : P 1) : ∀ n, 0 < n → P n := by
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
/-- The Collatz conjecture is equivalent to the ternary tower comparison at height 3. -/
theorem collatz_iff_ternary :
    (∀ n, 0 < n → ReachesOne n) ↔ Ternary ReachesOne := by
  constructor
  · intro H u hu _
    exact H _ (by omega)
  · intro h
    exact label_of_ternary reaches_invariant h ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

#print axioms label_of_ternary
#print axioms collatz_iff_ternary

end CollatzConjecture.TernaryTowerG3
