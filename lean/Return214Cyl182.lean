import Collatz.Community.Ledger.TriplingProfile214Core

/-!
# (2;1,4) return below the parent on the 2-adic cylinder k ≡ 182 mod 512

For every `k = 694 + 512 t`, the comparison `Q P (10+144k)` at the (2;1,4) parent follows from
`Q` at the smaller (2;1,4) parent `c = 9370 + 6912 t` (`below0`, `parent0`; c/B = 3/32).
No other profile is used. Found by the restricted word search of part m-f3191c395625
(gates only at (2;1,4) parents below B).
-/

namespace CollatzConjecture.Return214Cyl182

open TriplingProfile214 (Q target_iff)

theorem return_below {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hc0 : Q P (9370+6912*t)) :
    Q P (10+144*(694+512*t)) := by
  rw [target_iff hp]
  have s1 : P (49973+36864*t) ↔ P (74960+55296*t) := by
    rw [show 74960+55296*t = shortcutStep (49973+36864*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s2 : P (74960+55296*t) ↔ P (37480+27648*t) := by
    rw [show 37480+27648*t = shortcutStep (74960+55296*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s3 : P (37480+27648*t) ↔ P (18740+13824*t) := by
    rw [show 18740+13824*t = shortcutStep (37480+27648*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s4 : P (18740+13824*t) ↔ P (9370+6912*t) := by
    rw [show 9370+6912*t = shortcutStep (18740+13824*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s12 : P (1011953+746496*t) ↔ P (1517930+1119744*t) := by
    rw [show 1517930+1119744*t = shortcutStep (1011953+746496*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s13 : P (1517930+1119744*t) ↔ P (758965+559872*t) := by
    rw [show 758965+559872*t = shortcutStep (1517930+1119744*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s14 : P (758965+559872*t) ↔ P (1138448+839808*t) := by
    rw [show 1138448+839808*t = shortcutStep (758965+559872*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s15 : P (1138448+839808*t) ↔ P (569224+419904*t) := by
    rw [show 569224+419904*t = shortcutStep (1138448+839808*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s16 : P (569224+419904*t) ↔ P (284612+209952*t) := by
    rw [show 284612+209952*t = shortcutStep (569224+419904*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s17 : P (284612+209952*t) ↔ P (142306+104976*t) := by
    rw [show 142306+104976*t = shortcutStep (284612+209952*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s18 : P (142306+104976*t) ↔ P (71153+52488*t) := by
    rw [show 71153+52488*t = shortcutStep (142306+104976*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s19 : P (71153+52488*t) ↔ P (106730+78732*t) := by
    rw [show 106730+78732*t = shortcutStep (71153+52488*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s20 : P (106730+78732*t) ↔ P (53365+39366*t) := by
    rw [show 53365+39366*t = shortcutStep (106730+78732*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s21 : P (53365+39366*t) ↔ P (80048+59049*t) := by
    rw [show 80048+59049*t = shortcutStep (53365+39366*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s22 : P (80048+59049*t) ↔ P (160096+118098*t) := by
    rw [show 80048+59049*t = shortcutStep (160096+118098*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact (hp _).symm
  have s23 : P (160096+118098*t) ↔ P (320192+236196*t) := by
    rw [show 160096+118098*t = shortcutStep (320192+236196*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact (hp _).symm
  have s24 : P (320192+236196*t) ↔ P (213461+157464*t) := by
    rw [show 320192+236196*t = shortcutStep (213461+157464*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact (hp _).symm
  have s25 : P (213461+157464*t) ↔ P (142307+104976*t) := by
    rw [show 213461+157464*t = shortcutStep (142307+104976*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact (hp _).symm
  have s26 : P (142307+104976*t) ↔ P (94871+69984*t) := by
    rw [show 142307+104976*t = shortcutStep (94871+69984*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact (hp _).symm
  have s27 : P (94871+69984*t) ↔ P (63247+46656*t) := by
    rw [show 94871+69984*t = shortcutStep (63247+46656*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact (hp _).symm
  have s28 : P (63247+46656*t) ↔ P (126494+93312*t) := by
    rw [show 63247+46656*t = shortcutStep (126494+93312*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact (hp _).symm
  have s29 : P (126494+93312*t) ↔ P (84329+62208*t) := by
    rw [show 126494+93312*t = shortcutStep (84329+62208*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact (hp _).symm
  have s30 : P (84329+62208*t) ↔ P (9370+6912*t) := by
    have e : 9*(9370+6912*t)-1 = 84329+62208*t := by omega
    have q := hc0; unfold Q at q; rw [e] at q; exact q.symm
  have hu : P (5+72*(694+512*t)) ↔ P (9370+6912*t) := by
    rw [show 5+72*(694+512*t) = 49973+36864*t by ring]
    exact (s1 |>.trans s2 |>.trans s3 |>.trans s4)
  have hv : P (101+1458*(694+512*t)) ↔ P (9370+6912*t) := by
    rw [show 101+1458*(694+512*t) = 1011953+746496*t by ring]
    exact (s12 |>.trans s13 |>.trans s14 |>.trans s15 |>.trans s16 |>.trans s17 |>.trans s18 |>.trans s19 |>.trans s20 |>.trans s21 |>.trans s22 |>.trans s23 |>.trans s24 |>.trans s25 |>.trans s26 |>.trans s27 |>.trans s28 |>.trans s29 |>.trans s30)
  exact hu.trans hv.symm

theorem below0 (t : ℕ) : 9370+6912*t < 10+144*(694+512*t) := by omega

theorem parent0 (t : ℕ) : (9370+6912*t) % 144 = 10 := by omega

end CollatzConjecture.Return214Cyl182

#print axioms CollatzConjecture.Return214Cyl182.return_below
