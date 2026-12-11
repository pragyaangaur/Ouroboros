import Collatz.Community.Ledger.AffineWord

/-!
# (2;1,4) comparison with no gate on 14 more 2-adic cylinders of k mod 131072

Each theorem proves `Q P (10+144k)` outright on one class of `k` mod 131072, with no hypothesis at
any other parent, checked by `AffineWord.q_of_words`. These are the new gate-free classes among the
lifts of the gated mod-32768 classes (depth 26, part m-f3191c395625).
-/

namespace CollatzConjecture.Return214Free128k

open AffineWord AffineWord.Move

theorem c14164m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(145236+131072*t)) :=
  q_of_words hp 145236 131072 [O,H,H,H,O,O,O,O,H,O,O,O,O,H,O,H,H,O,H,H,o]
    [O,H,H,O,H,H,O,H,H,O,H,H,H,O,H,O,H] (by decide) t

theorem c30772m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(161844+131072*t)) :=
  q_of_words hp 161844 131072 [O,H,H,H,O,O,O,O,O,O,H,O,H,O,H,H,O,H,H,o]
    [O,H,H,O,H,H,H,H,O,H,H,O,O,H,H,H] (by decide) t

theorem c32064m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(163136+131072*t)) :=
  q_of_words hp 163136 131072 [O,H,H,H,O,H,O,H,O,O,O,O,O,H,O,H,H,O,H,H,o]
    [O,H,H,H,O,O,H,O,H,H,H,H,H,H,H,O,H] (by decide) t

theorem c35062m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(166134+131072*t)) :=
  q_of_words hp 166134 131072 [O,H,H,H,H,O,H,H,O,O,O,O,H,O,H,H,O,H,H,o]
    [O,H,O,H,H,H,H,H,O,H,H,H,H,H,H,H] (by decide) t

theorem c63316m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(194388+131072*t)) :=
  q_of_words hp 194388 131072 [O,H,H,H,O,O,O,O,H,O,O,O,O,H,O,H,H,H,H,o]
    [O,H,H,O,H,H,O,H,H,O,H,H,H,O,H,H] (by decide) t

theorem c68148m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(199220+131072*t)) :=
  q_of_words hp 199220 131072 [O,H,H,H,O,O,O,O,O,O,H,O,O,O,H,O,H,H,H,H,o]
    [O,H,H,O,H,H,H,H,O,H,O,H,O,H,O,H,H] (by decide) t

theorem c86470m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(217542+131072*t)) :=
  q_of_words hp 217542 131072 [O,H,H,H,H,O,H,O,O,H,O,O,H,O,O,H,H,O,H,H,o]
    [O,H,O,H,H,O,H,H,H,H,H,H,H,O,H,H,H] (by decide) t

theorem c89588m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(220660+131072*t)) :=
  q_of_words hp 220660 131072 [O,H,H,H,O,O,O,O,O,H,H,H,O,O,O,H,H,O,H,H,o]
    [O,H,H,O,H,H,H,O,H,O,H,H,H,O,H,H,H] (by decide) t

theorem c91824m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(222896+131072*t)) :=
  q_of_words hp 222896 131072 [O,H,H,H,O,H,O,O,O,H,H,O,O,H,H,H,O,O,H,H,o]
    [O,H,H,H,O,H,H,H,O,H,H,O,H,H,H,H,H] (by decide) t

theorem c96308m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(227380+131072*t)) :=
  q_of_words hp 227380 131072 [O,H,H,H,O,O,O,O,O,O,H,O,H,O,H,H,O,H,H,o]
    [O,H,H,O,H,H,H,H,O,H,H,O,O,H,H,H] (by decide) t

theorem c100598m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(231670+131072*t)) :=
  q_of_words hp 231670 131072 [O,H,H,H,H,O,H,H,O,O,O,O,H,O,H,H,O,H,H,o]
    [O,H,O,H,H,H,H,H,O,H,H,H,H,H,H,H] (by decide) t

theorem c112692m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(243764+131072*t)) :=
  q_of_words hp 243764 131072 [O,H,H,H,O,O,O,O,O,O,H,O,H,O,H,H,O,O,H,H,o]
    [O,H,H,O,H,H,H,H,O,H,H,O,O,H,H,O,H] (by decide) t

theorem c116982m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(248054+131072*t)) :=
  q_of_words hp 248054 131072 [O,H,H,H,H,O,H,H,O,O,O,O,H,O,H,H,O,O,H,H,o]
    [O,H,O,H,H,H,H,H,O,H,H,H,H,H,H,O,H] (by decide) t

theorem c128852m131072 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(259924+131072*t)) :=
  q_of_words hp 259924 131072 [O,H,H,H,O,O,O,O,H,O,O,O,O,H,O,H,H,H,H,o]
    [O,H,H,O,H,H,O,H,H,O,H,H,H,O,H,H] (by decide) t

end CollatzConjecture.Return214Free128k

#print axioms CollatzConjecture.Return214Free128k.c14164m131072
