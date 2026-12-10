import Collatz.Community.Ledger.DeepTowerJumpTwo

/-!
# The level-4 tower jump is the Collatz conjecture

Core of the level-4 certificate, with the same method as `TowerJumpLevelThree`, at level 4: the binary comparison
`P (2^4 u - 1) → P (2^(4+1) u - 1)` with shortcut invariance and `P 1` gives `P n` for all
positive `n`. The certificate is a split tree whose leaves carry move words. To keep the source
short the words are stored compressed by a fixed substitution table, `expand` restores them, and
`check` replays every leaf. One kernel evaluation per top-level piece of the tree checks it.
-/

namespace CollatzConjecture.TowerJumpLevelFourCore

open TowerJumpIsCollatz

abbrev F (P : ℕ → Prop) (x : ℕ) := P (x - 1)

/-- The level-4 binary comparison. -/
def Binary (P : ℕ → Prop) : Prop := ∀ u : ℕ, 0 < u → P (16*u-1) → P (32*u-1)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : Binary P)

include hp

theorem oddEdge {x y : ℕ} (eqn : x+1 = 2*y) : F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_even _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

theorem evenEdge {x y : ℕ} (hx : 0 < x) (eqn : 3*x = 2*y) :
    F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_odd _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

theorem freeJump {x : ℕ} (hx : x % 4 = 3) : F P x ↔ F P (3*x) := by
  let q := x/4
  have ex : x = 4*q+3 := by dsimp [q]; omega
  exact (oddEdge hp (y:=2*q+2) (by omega)).trans
    ((evenEdge hp (y:=3*q+3) (by omega) (by omega)).trans
    (((oddEdge hp (x:=6*q+5) (by omega)).symm).trans
    (oddEdge hp (x:=3*x) (by omega)).symm))

omit hp in
def Descent (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ t : ℕ, ∃ y, 2 ≤ y ∧ y < a*t+b ∧ (F P y → F P (a*t+b))

omit hp in
theorem splitTwo {a b : ℕ} (h0 : Descent P (2*a) b)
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
theorem splitThree {a b : ℕ} (h0 : Descent P (3*a) b)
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

abbrev Aff := ℕ × ℕ

def atIndex (p : Aff) (t : ℕ) := p.1*t + p.2

def aligns (L : ℕ) (x : Aff) (s R : ℕ) (y : Aff) : Bool :=
  decide (L*x.1 = R*y.1 ∧ L*x.2+s = R*y.2)

omit hp in
theorem aligns_sound {L s R : ℕ} {x y : Aff} (h : aligns L x s R y = true) (t : ℕ) :
    L*atIndex x t+s = R*atIndex y t := by
  obtain ⟨h1,h2⟩ := of_decide_eq_true h
  unfold atIndex
  calc L*(x.1*t+x.2)+s = (L*x.1)*t+(L*x.2+s) := by ring
       _ = R*(y.1*t+y.2) := by rw [h1,h2]; ring

def residue (p : Aff) (m r : ℕ) : Bool := decide (p.1 % m = 0 ∧ p.2 % m = r)

omit hp in
theorem residue_sound {p : Aff} {m r : ℕ} (h : residue p m r = true) (t : ℕ) :
    atIndex p t % m = r := by
  obtain ⟨h0,hr⟩ := of_decide_eq_true h
  unfold atIndex
  rw [Nat.add_mod, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, hr]

inductive Move where
  | halfOdd | invHalfOdd | toThree | toTwo | freeUp | freeDown | binaryDown

def parseMove : Char → Option Move
  | 'A' => some .halfOdd
  | 'a' => some .invHalfOdd
  | 'B' => some .toThree
  | 'b' => some .toTwo
  | 'J' => some .freeUp
  | 'j' => some .freeDown
  | 'p' => some .binaryDown
  | _ => none

def next (m : Move) (x : Aff) : Aff :=
  match m with
  | .halfOdd => (x.1/2, (x.2+1)/2)
  | .invHalfOdd => (2*x.1, 2*x.2-1)
  | .toThree => (3*x.1/2, 3*x.2/2)
  | .toTwo => (2*x.1/3, 2*x.2/3)
  | .freeUp => (3*x.1,3*x.2)
  | .freeDown => (x.1/3,x.2/3)
  | .binaryDown => (x.1/2,x.2/2)

def permitted (m : Move) (x y : Aff) : Bool :=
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
theorem permitted_sound {x y : Aff} (m : Move)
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

def replay (x : Aff) : List Char → Option Aff
  | [] => some x
  | c :: w => do
    let m ← parseMove c
    let y := next m x
    if permitted m x y then replay y w else none

include hb in
theorem replay_sound (w : List Char) (x z : Aff)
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

def validLeaf (x : Aff) (word : List Char) : Bool :=
  match replay x word with
  | some y => decide (0 < x.2 ∧ 2 ≤ y.2 ∧ y.1 ≤ x.1 ∧ y.2 < x.2)
  | none => false

include hb in
theorem validLeaf_sound (a b : ℕ) (w : List Char)
    (v : validLeaf (a,b) w = true) : Descent P a b := by
  cases e : replay (a,b) w with
  | none => simp [validLeaf,e] at v
  | some z =>
    have ⟨_,lo,sl,base⟩ : 0 < b ∧ 2 ≤ z.2 ∧ z.1 ≤ a ∧ z.2 < b := by simpa [validLeaf,e] using v
    intro t
    refine ⟨atIndex z t, ?_, ?_, replay_sound hp hb _ _ _ e t⟩
    · unfold atIndex; omega
    · unfold atIndex; exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t sl) base

def rule : Char → Option String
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

def expandC : ℕ → Char → List Char
  | 0, c => [c]
  | n+1, c => match rule c with
    | some s => s.toList.flatMap (expandC n)
    | none => [c]

def expand (s : String) : List Char := s.toList.flatMap (expandC 200)

inductive Cert where
  | leaf (w : String)
  | two (l r : Cert)
  | three (l m r : Cert)

def check : Cert → ℕ → ℕ → Bool
  | .leaf w, a, b => validLeaf (a,b) (expand w)
  | .two l r, a, b => check l (2*a) b && check r (2*a) (b+a)
  | .three l m r, a, b => check l (3*a) b && check m (3*a) (b+a) && check r (3*a) (b+2*a)

include hb in
theorem check_sound (c : Cert) (a b : ℕ) (h : check c a b = true) : Descent P a b := by
  induction c generalizing a b with
  | leaf w => exact validLeaf_sound hp hb a b _ h
  | two l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    exact splitTwo (ihl _ _ h.1) (ihr _ _ h.2)
  | three l m r ihl ihm ihr =>
    simp only [check, Bool.and_eq_true] at h
    exact splitThree (ihl _ _ h.1.1) (ihm _ _ h.1.2) (ihr _ _ h.2)


end CollatzConjecture.TowerJumpLevelFourCore
