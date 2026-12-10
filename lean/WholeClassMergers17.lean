import Collatz.Community.Ledger.WholeClassMergers

/-! # Whole-class mergers of the (2;1,4) parents at depth `m = 17`

All 164 minimal classes `k ≡ k₀ mod 2^17` (not already covered at a smaller depth) on which
`B = 10 + 144 k` and `9B - 1` reach the same affine form after 21 steps each. Checked by
`decide` through `WholeClassMergers.merges`. -/

namespace CollatzConjecture.WholeClassMergers17
open CollatzConjecture WholeClassMergers

def classes : List ℕ := [240, 919, 1815, 1832, 2175, 2431, 2908, 2928, 3099, 3351, 6615, 6655, 6760, 7536, 8503, 8999, 10484, 13556, 14039, 14164, 15444, 15448, 17072, 17319, 25767, 26884, 27184, 28016, 29759, 31393, 32064, 33336, 33460, 33972, 34599, 36468, 37620, 38172, 38200, 38519, 39540, 39963, 42111, 43247, 43431, 43479, 44327, 45483, 45776, 45863, 47928, 49415, 50559, 51952, 52336, 53544, 53591, 54072, 54743, 56068, 58311, 58439, 59607, 60676, 64375, 65336, 65840, 65848, 65943, 66583, 66903, 67120, 67927, 68148, 69119, 70192, 71979, 72372, 72756, 74024, 74484, 74667, 75383, 76596, 77111, 77478, 77659, 77687, 78172, 78687, 79275, 79895, 80111, 80919, 81156, 81759, 82516, 82550, 84567, 85284, 85588, 86237, 86470, 87073, 89351, 89588, 89991, 90487, 90945, 90972, 91824, 91844, 92387, 93559, 94591, 94776, 95024, 95031, 95103, 97559, 97744, 97799, 98367, 98404, 98856, 99632, 99755, 99815, 100161, 102096, 102580, 103883, 104156, 104816, 105476, 105879, 108455, 109095, 109652, 110167, 111359, 112180, 112692, 113460, 113623, 114327, 115463, 116287, 116982, 117352, 118414, 119895, 120112, 120438, 120695, 121431, 122407, 123159, 123431, 123688, 126385, 129628, 130484, 130908]

theorem classes_ok : classes.all (fun k => merges 17 k 21 21) = true := by decide +kernel

theorem classes_q {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k₀ : ℕ}
    (hk : k₀ ∈ classes) (t : ℕ) :
    P (10 + 144 * (k₀ + 2 ^ 17 * t)) ↔ P (9 * (10 + 144 * (k₀ + 2 ^ 17 * t)) - 1) :=
  q_of_merges hp ((List.all_eq_true.mp classes_ok) _ hk) t

#print axioms classes_q
end CollatzConjecture.WholeClassMergers17
