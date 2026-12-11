import Collatz.Community.Ledger.AffineWord

/-!
# (2;1,4) comparison with no gate on 33 more 2-adic cylinders of k mod 32768

Each theorem proves `Q P (10+144k)` outright on one class of `k` mod 32768, with no hypothesis at any
other parent, by two move words checked with `AffineWord.q_of_words`. With `Return214Cylinders`,
`Return214Free` and `Return214Free16k` this lands every gate-free class mod 32768 found by the
depth-26 search of part m-f3191c395625 (93 of 32768).
-/

namespace CollatzConjecture.Return214Free32k

open AffineWord AffineWord.Move

theorem c756m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(33524+32768*t)) :=
  q_of_words hp 33524 32768 [O,H,H,H,O,O,O,O,O,H,H,O,O,H,H,O,H,H,o]
    [O,H,H,O,H,H,H,O,H,H,H,O,H,H,H] (by decide) t

theorem c1655m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(34423+32768*t)) :=
  q_of_words hp 34423 32768 [O,H,H,O,O,O,O,H,H,H,O,O,O,H,H,O,H,H,o]
    [O,O,H,H,H,H,O,H,H,O,H,H,H,H,H] (by decide) t

theorem c2519m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(35287+32768*t)) :=
  q_of_words hp 35287 32768 [O,H,H,O,O,O,O,H,O,H,H,H,O,H,O,O,H,H,o]
    [O,O,H,H,H,H,H,H,H,O,H,O,H,H,H] (by decide) t

theorem c3332m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(36100+32768*t)) :=
  q_of_words hp 36100 32768 [O,H,H,H,O,O,O,H,H,O,O,H,H,H,O,O,H,H,o]
    [O,H,H,O,H,O,H,H,H,H,H,H,H,H,H] (by decide) t

theorem c3959m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(36727+32768*t)) :=
  q_of_words hp 36727 32768 [O,H,H,O,O,O,O,H,H,H,O,H,H,O,O,O,H,H,o]
    [O,O,H,H,H,H,O,H,H,H,H,H,H,O,H] (by decide) t

theorem c4903m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(37671+32768*t)) :=
  q_of_words hp 37671 32768 [O,H,H,O,O,O,O,O,H,O,H,H,H,H,O,O,H,H,o]
    [O,O,H,H,H,O,H,H,H,O,H,H,H,H,H] (by decide) t

theorem c5847m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(38615+32768*t)) :=
  q_of_words hp 38615 32768 [O,H,H,O,O,O,O,H,O,H,H,O,O,O,O,O,H,H,o,h,o,o,o,o]
    [O,O,H,H,H,H,H,H,H,H] (by decide) t

theorem c6383m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(39151+32768*t)) :=
  q_of_words hp 39151 32768 [O,H,H,O,O,O,H,H,O,O,O,H,O,H,H,O,H,H,o]
    [O,O,H,H,O,O,H,H,H,H,H,H,H,H,H] (by decide) t

theorem c6964m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(39732+32768*t)) :=
  q_of_words hp 39732 32768 [O,H,H,H,O,O,O,O,O,O,H,H,O,H,H,O,H,H,o]
    [O,H,H,O,H,H,H,H,O,O,H,H,H,H,H] (by decide) t

theorem c7252m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(40020+32768*t)) :=
  q_of_words hp 40020 32768 [O,H,H,H,O,O,O,O,H,O,O,H,O,H,H,O,H,H,o]
    [O,H,H,O,H,H,O,H,H,H,H,O,H,H,H] (by decide) t

theorem c8599m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(41367+32768*t)) :=
  q_of_words hp 41367 32768 [O,H,H,O,O,O,O,H,O,O,O,O,H,O,H,H,H,H,o]
    [O,O,H,H,H,H,H,O,O,H,H,H,O,H,H] (by decide) t

theorem c9239m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(42007+32768*t)) :=
  q_of_words hp 42007 32768 [O,H,H,O,O,O,O,H,O,O,H,O,H,H,O,O,H,H,o]
    [O,O,H,H,H,H,H,O,H,H,O,H,H,O,H] (by decide) t

theorem c9520m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(42288+32768*t)) :=
  q_of_words hp 42288 32768 [O,H,H,H,O,H,O,O,O,H,O,H,H,H,O,O,H,H,o]
    [O,H,H,H,O,H,H,H,H,O,H,H,H,H,H] (by decide) t

theorem c10367m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(43135+32768*t)) :=
  q_of_words hp 43135 32768 [O,H,H,O,O,O,H,O,O,O,O,O,H,O,H,H,H,H,o]
    [O,O,H,H,O,H,H,H,H,H,O,H,O,H,H] (by decide) t

theorem c10623m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(43391+32768*t)) :=
  q_of_words hp 43391 32768 [O,H,H,O,O,O,H,O,O,O,O,H,O,H,H,O,H,H,o]
    [O,O,H,H,O,H,H,H,H,O,H,H,H,O,H] (by decide) t

theorem c13112m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(45880+32768*t)) :=
  q_of_words hp 45880 32768 [O,H,H,H,O,H,H,H,H,O,O,H,H,O,O,O,H,H,o]
    [O,H,H,H,H,H,H,H,H,H,H,H,H,O,H] (by decide) t

theorem c14935m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(47703+32768*t)) :=
  q_of_words hp 47703 32768 [O,H,H,O,O,O,O,H,O,H,O,H,H,H,O,O,H,H,o]
    [O,O,H,H,H,H,H,H,O,O,H,H,H,H,H] (by decide) t

theorem c15028m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(47796+32768*t)) :=
  q_of_words hp 47796 32768 [O,H,H,H,O,O,O,O,O,O,O,H,O,H,H,O,H,H,o]
    [O,H,H,O,H,H,H,H,H,O,H,O,H,O,H] (by decide) t

theorem c15412m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(48180+32768*t)) :=
  q_of_words hp 48180 32768 [O,H,H,H,O,O,O,O,O,O,H,O,H,H,O,O,H,H,o,h,o,o]
    [O,H,H,O,H,H,H,H,O,H,H,H] (by decide) t

theorem c15728m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(48496+32768*t)) :=
  q_of_words hp 48496 32768 [O,H,H,H,O,H,O,O,O,O,H,H,H,H,O,O,H,H,o]
    [O,H,H,H,O,H,H,O,H,H,H,H,H,H,H] (by decide) t

theorem c17244m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(50012+32768*t)) :=
  q_of_words hp 50012 32768 [O,H,H,H,O,O,H,O,O,O,H,O,H,H,O,O,H,H,o]
    [O,H,H,O,O,H,H,H,H,H,H,H,H,O,H] (by decide) t

theorem c18343m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(51111+32768*t)) :=
  q_of_words hp 51111 32768 [O,H,H,O,O,O,O,O,H,O,O,O,H,O,H,H,H,H,o]
    [O,O,H,H,H,O,H,H,O,H,H,H,O,H,H] (by decide) t

theorem c18983m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(51751+32768*t)) :=
  q_of_words hp 51751 32768 [O,H,H,O,O,O,O,O,H,O,H,O,H,H,O,O,H,H,o]
    [O,O,H,H,H,O,H,H,H,H,O,H,H,O,H] (by decide) t

theorem c18992m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(51760+32768*t)) :=
  q_of_words hp 51760 32768 [O,H,H,H,O,H,O,O,O,H,O,O,H,H,O,O,H,H,o]
    [O,H,H,H,O,H,H,H,H,H,O,H,H,O,H] (by decide) t

theorem c21931m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(54699+32768*t)) :=
  q_of_words hp 54699 32768 [O,H,H,O,O,H,O,H,H,O,H,O,H,H,O,O,H,H,o]
    [O,O,H,O,H,H,H,H,H,H,H,H,H,H,H] (by decide) t

theorem c24839m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(57607+32768*t)) :=
  q_of_words hp 57607 32768 [O,H,H,O,O,O,O,O,O,H,O,O,H,O,H,H,H,H,o]
    [O,O,H,H,H,O,O,H,H,H,H,H,O,H,H] (by decide) t

theorem c25144m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(57912+32768*t)) :=
  q_of_words hp 57912 32768 [O,H,H,H,O,H,H,H,H,O,O,O,O,H,H,O,H,H,o]
    [O,H,H,H,H,H,H,H,H,O,H,H,H,H,H] (by decide) t

theorem c27240m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(60008+32768*t)) :=
  q_of_words hp 60008 32768 [O,H,H,H,O,H,H,O,O,O,O,H,O,H,H,O,H,H,o]
    [O,H,H,H,H,O,H,O,H,H,H,H,H,H,H] (by decide) t

theorem c27927m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(60695+32768*t)) :=
  q_of_words hp 60695 32768 [O,H,H,O,O,O,O,H,O,O,H,H,H,H,O,O,H,H,o]
    [O,O,H,H,H,H,H,O,H,O,H,H,H,H,H] (by decide) t

theorem c28968m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(61736+32768*t)) :=
  q_of_words hp 61736 32768 [O,H,H,H,O,H,H,O,O,H,O,O,O,H,H,O,H,H,o]
    [O,H,H,H,H,O,H,H,H,H,H,O,H,H,H] (by decide) t

theorem c29015m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(61783+32768*t)) :=
  q_of_words hp 61783 32768 [O,H,H,O,O,O,O,H,O,H,O,O,H,H,O,O,H,H,o]
    [O,O,H,H,H,H,H,H,O,H,O,H,H,O,H] (by decide) t

theorem c30167m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(62935+32768*t)) :=
  q_of_words hp 62935 32768 [O,H,H,O,O,O,O,H,O,H,H,H,O,O,O,O,H,H,o,h,o,o]
    [O,O,H,H,H,H,H,H,H,O,H,H] (by decide) t

theorem c31771m32768 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    TriplingProfile214.Q P (10+144*(64539+32768*t)) :=
  q_of_words hp 64539 32768 [O,H,H,O,O,H,O,O,O,H,H,O,O,H,H,O,H,H,o]
    [O,O,H,O,H,O,H,H,H,H,H,H,H,H,H] (by decide) t

end CollatzConjecture.Return214Free32k

#print axioms CollatzConjecture.Return214Free32k.c756m32768
