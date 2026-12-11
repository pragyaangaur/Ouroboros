import Collatz.Community.Ledger.TriplingProfile214Core

/-!
# A (2;1,4) return below the parent, using only (2;1,4)

For every `k = 125622 + 124416 t` (so `k ≡ 1206 mod 124416`), `Q P B` at the (2;1,4) parent
`B = 10 + 144 k` follows from `Q P c` at the (2;1,4) parent `c = 1695898 + 1679616 t`, and
`c < B` (slope ratio `3/32`). No other profile and no helper above `B` is used. Route:
`u = 5+72k` reaches `c` in 4 shortcut steps; `v = 101+1458k` and `9c−1` both reach
`14488004 + 14348907 t` (in 10 and 8 steps). Found by a meet-in-the-middle search restricted to
(2;1,4) gates below `B` (part m-f3191c395625).
-/

namespace CollatzConjecture.Return214Below

open TriplingProfile214 (Q target_iff)

theorem return_below {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hc : Q P (1695898+1679616*t)) : Q P (10+144*(125622+124416*t)) := by
  rw [target_iff hp]
  have s1 : P (9044789+8957952*t) ↔ P (13567184+13436928*t) := by
    rw [show 13567184+13436928*t = shortcutStep (9044789+8957952*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s2 : P (13567184+13436928*t) ↔ P (6783592+6718464*t) := by
    rw [show 6783592+6718464*t = shortcutStep (13567184+13436928*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s3 : P (6783592+6718464*t) ↔ P (3391796+3359232*t) := by
    rw [show 3391796+3359232*t = shortcutStep (6783592+6718464*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s4 : P (3391796+3359232*t) ↔ P (1695898+1679616*t) := by
    rw [show 1695898+1679616*t = shortcutStep (3391796+3359232*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s12 : P (183156977+181398528*t) ↔ P (274735466+272097792*t) := by
    rw [show 274735466+272097792*t = shortcutStep (183156977+181398528*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s13 : P (274735466+272097792*t) ↔ P (137367733+136048896*t) := by
    rw [show 137367733+136048896*t = shortcutStep (274735466+272097792*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s14 : P (137367733+136048896*t) ↔ P (206051600+204073344*t) := by
    rw [show 206051600+204073344*t = shortcutStep (137367733+136048896*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s15 : P (206051600+204073344*t) ↔ P (103025800+102036672*t) := by
    rw [show 103025800+102036672*t = shortcutStep (206051600+204073344*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s16 : P (103025800+102036672*t) ↔ P (51512900+51018336*t) := by
    rw [show 51512900+51018336*t = shortcutStep (103025800+102036672*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s17 : P (51512900+51018336*t) ↔ P (25756450+25509168*t) := by
    rw [show 25756450+25509168*t = shortcutStep (51512900+51018336*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s18 : P (25756450+25509168*t) ↔ P (12878225+12754584*t) := by
    rw [show 12878225+12754584*t = shortcutStep (25756450+25509168*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s19 : P (12878225+12754584*t) ↔ P (19317338+19131876*t) := by
    rw [show 19317338+19131876*t = shortcutStep (12878225+12754584*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s20 : P (19317338+19131876*t) ↔ P (9658669+9565938*t) := by
    rw [show 9658669+9565938*t = shortcutStep (19317338+19131876*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s21 : P (9658669+9565938*t) ↔ P (14488004+14348907*t) := by
    rw [show 14488004+14348907*t = shortcutStep (9658669+9565938*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s22 : P (15263081+15116544*t) ↔ P (22894622+22674816*t) := by
    rw [show 22894622+22674816*t = shortcutStep (15263081+15116544*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s23 : P (22894622+22674816*t) ↔ P (11447311+11337408*t) := by
    rw [show 11447311+11337408*t = shortcutStep (22894622+22674816*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s24 : P (11447311+11337408*t) ↔ P (17170967+17006112*t) := by
    rw [show 17170967+17006112*t = shortcutStep (11447311+11337408*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s25 : P (17170967+17006112*t) ↔ P (25756451+25509168*t) := by
    rw [show 25756451+25509168*t = shortcutStep (17170967+17006112*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s26 : P (25756451+25509168*t) ↔ P (38634677+38263752*t) := by
    rw [show 38634677+38263752*t = shortcutStep (25756451+25509168*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s27 : P (38634677+38263752*t) ↔ P (57952016+57395628*t) := by
    rw [show 57952016+57395628*t = shortcutStep (38634677+38263752*t) by rw [shortcutStep, if_neg (fun h => by have := Nat.even_iff.mp h; omega)]; omega]; exact hp _
  have s28 : P (57952016+57395628*t) ↔ P (28976008+28697814*t) := by
    rw [show 28976008+28697814*t = shortcutStep (57952016+57395628*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have s29 : P (28976008+28697814*t) ↔ P (14488004+14348907*t) := by
    rw [show 14488004+14348907*t = shortcutStep (28976008+28697814*t) by rw [shortcutStep, if_pos (Nat.even_iff.mpr (by omega))]; omega]; exact hp _
  have hu : P (5+72*(125622+124416*t)) ↔ P (1695898+1679616*t) := by
    rw [show 5+72*(125622+124416*t) = 9044789+8957952*t by ring]
    exact (s1 |>.trans s2 |>.trans s3 |>.trans s4)
  have hv : P (101+1458*(125622+124416*t)) ↔ P (14488004+14348907*t) := by
    rw [show 101+1458*(125622+124416*t) = 183156977+181398528*t by ring]
    exact (s12 |>.trans s13 |>.trans s14 |>.trans s15 |>.trans s16 |>.trans s17 |>.trans s18 |>.trans s19 |>.trans s20 |>.trans s21)
  have hz : P (15263081+15116544*t) ↔ P (14488004+14348907*t) :=
    (s22 |>.trans s23 |>.trans s24 |>.trans s25 |>.trans s26 |>.trans s27 |>.trans s28 |>.trans s29)
  have h9 : P (1695898+1679616*t) ↔ P (15263081+15116544*t) := by
    have e : 9*(1695898+1679616*t)-1 = 15263081+15116544*t := by omega
    unfold Q at hc; rw [e] at hc; exact hc
  rw [hu, hv, ← hz, ← h9]

theorem below (t : ℕ) : 1695898+1679616*t < 10+144*(125622+124416*t) := by omega

theorem parent (t : ℕ) : (1695898+1679616*t) % 144 = 10 := by omega

end CollatzConjecture.Return214Below

#print axioms CollatzConjecture.Return214Below.return_below
