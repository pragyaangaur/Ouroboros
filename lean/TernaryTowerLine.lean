import Collatz.Community.Ledger.TernaryTowerG0
import Collatz.Community.Ledger.TernaryTowerG1
import Collatz.Community.Ledger.TernaryTowerG2
import Collatz.Community.Ledger.TernaryExactG0
import Collatz.Community.Ledger.TernaryExactG1
import Collatz.Community.Ledger.TernaryBackG0
import Collatz.Community.Ledger.TernaryBackG1
import Collatz.Community.Ledger.TernaryBackG2

/-!
# The ternary tower line in one statement

This file gathers the landed ternary tower files. Anton's comparison (K) reads
`P (3^g w - 1) ↔ P (3^(g+2) w - 1)`. For `ReachesOne`, each of the following is equivalent to
the Collatz conjecture:

* the forward half over all positive `w`, at heights `g = 0, 1, 2` (`TernaryTowerG*`);
* the forward half over positive `w` with `3 ∤ w`, at heights `g = 0, 1` (`TernaryExactG*`);
* the backward half over positive `w` with `3^g w - 1 > 0`, at heights `g = 0, 1, 2`
  (`TernaryBackG*`).

So a family `T` of tower comparisons that contains a full height of either half is already as
strong as the conjecture. What is left open on this line is any family thinner than one full
height. Computed but not landed: the forward half closes at `g = 3` with 1091 leaves, the exact
forward half at `g = 2` with 383 leaves, and the forward search at `g = 4` did not finish in
40 minutes. The forward half restricted to `w ≡ 1 (mod 2^k)` closes for `k ≤ 6` and was left
open at `k = 8` by the search.
-/

namespace CollatzConjecture.TernaryTowerLine

/-- Every landed form of the ternary comparison (K) is equivalent to the Collatz conjecture. -/
theorem collatz_iff_each_ternary_form :
    ((∀ n, 0 < n → ReachesOne n) ↔ TernaryTowerG0.Ternary ReachesOne) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ TernaryTowerG1.Ternary ReachesOne) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ TernaryTowerG2.Ternary ReachesOne) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ TernaryExactG0.Ternary ReachesOne) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ TernaryExactG1.Ternary ReachesOne) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ TernaryBackG0.Ternary ReachesOne) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ TernaryBackG1.Ternary ReachesOne) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ TernaryBackG2.Ternary ReachesOne) :=
  ⟨TernaryTowerG0.collatz_iff_ternary, TernaryTowerG1.collatz_iff_ternary,
   TernaryTowerG2.collatz_iff_ternary, TernaryExactG0.collatz_iff_ternary,
   TernaryExactG1.collatz_iff_ternary, TernaryBackG0.collatz_iff_ternary,
   TernaryBackG1.collatz_iff_ternary, TernaryBackG2.collatz_iff_ternary⟩

/-- The two halves of (K) at height 1 are equivalent to each other. -/
theorem forward_iff_backward_g1 :
    TernaryTowerG1.Ternary ReachesOne ↔ TernaryBackG1.Ternary ReachesOne :=
  TernaryTowerG1.collatz_iff_ternary.symm.trans TernaryBackG1.collatz_iff_ternary

#print axioms collatz_iff_each_ternary_form
#print axioms forward_iff_backward_g1

end CollatzConjecture.TernaryTowerLine
