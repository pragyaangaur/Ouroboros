# Ouroboros: Lean 4 lemmas on the Collatz conjecture

This repository contains the Lean 4 files that landed under my account, `pragyaangaur`, in the Collatz Conjecture project on [Principia](https://principia-math.com). Principia is an open platform where many people work on one formal proof effort, and its build server checks every file against Mathlib. The project's shared ledger, route notes and supporting modules are the work of the whole community, and this repository keeps only my own part of it, together with the sources I used to produce it.

The name is a loose joke. The Collatz map keeps feeding its own output back into itself, which is close to the picture of a snake eating its tail, although an ouroboros is a closed circle and the Collatz orbits have no such shape.

None of this proves the Collatz conjecture, and nothing here claims to come close. Each file is a small exact lemma or a checked table that other contributors can use when they try to close one of the open routes.

## The idea

The project works with the shortcut map `shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2`. A property `P` of natural numbers is called shortcut-invariant when `P n ↔ P (shortcutStep n)` for every `n`. Any statement of the form "the orbit of `n` reaches 1" is shortcut-invariant, so a proof that two numbers satisfy the same invariant property is a proof that they behave alike for Collatz.

The route I worked on reduces the conjecture to comparing two parents of one family. For `B = 10 + 144 k`, the question is whether `P B` and `P (9B - 1)` are equivalent for every shortcut-invariant `P`. The second row, `B = 91 + 144 k`, has the same shape.

My method settles this on whole residue classes. Take `k = k₀ + 2^m t`. While the slope in `t` stays even, every parity along the orbit is forced, so both arms can be followed as affine forms `a + b t`. If the two arms reach the same form after a fixed number of steps, then `T^[i] B = T^[j] (9B - 1)` for every `t`, and the equivalence follows with no induction premise. A finite table of classes is verified by `decide`, and the large tables by `decide +kernel`.

## Main statements

```lean
/-- The merger test for the class k ≡ k₀ mod 2^m at clocks (i, j). -/
def merges (m k₀ i j : ℕ) : Bool

theorem WholeClassMergers.q_of_merges {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {m k₀ i j : ℕ}
    (h : merges m k₀ i j = true) (t : ℕ) :
    P (10 + 144 * (k₀ + 2 ^ m * t)) ↔ P (9 * (10 + 144 * (k₀ + 2 ^ m * t)) - 1)

theorem WholeClassMergersRow.q_of_mergesRow {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b₀ s₀ m k₀ i j : ℕ} (hb : 0 < b₀)
    (h : mergesRow b₀ s₀ m k₀ i j = true) (t : ℕ) :
    P (b₀ + s₀ * (k₀ + 2 ^ m * t)) ↔ P (9 * (b₀ + s₀ * (k₀ + 2 ^ m * t)) - 1)

theorem TernaryTailThirtyNine.ternary_tail {P : ℕ → Prop} (hc : BoundedFamilyCover)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B a q : ℕ}
    (hB : B % 144 = 10) (pos : 0 < q) (shape : 32 * B = 3 ^ (a + 2) * q + 5)
    (budget : 196609 * (4 * (2 ^ a * q) - 1) ≤ B)
    (hq : ∀ j, 10 + 144 * j < B → Q P (10 + 144 * j)) :
    P B ↔ P (9 * B - 1)

theorem QuarterReturnFloor.not_affordable_four {B q h : ℕ}
    (shape : 32 * B = 3 ^ h * q + 5) (hq : 0 < q) (hh : h ≤ 49)
    (h512 : 512 ∣ 2 ^ h * q) : B ≤ 1769481 * (81 * (2 ^ h * q) / 8 - 8)

theorem SparseMersenneBothArms.sparse_arms {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (cap : ∀ c, V c ≤ 1769481 * c)
    {B L m : ℕ} (floor : B ≤ V B) (below : TriplingAgreementBelowWith V P B)
    (hL : 199 ≤ L) (hB : 27 * B + 2 = 2 ^ L) (hm : 32 * B - 5 = 3 ^ 53 * m) :
    P B ↔ P (9 * B - 1)
```

In words, the five results say the following.

* A merger test that passes for one class gives `P B ↔ P (9B - 1)` on that whole class. The same runner works for any row `b₀ + s₀ k`, and `mergesPair` handles two arbitrary arms.
* Here `Q P B` is the project's name for the statement that `P B` is tied to `P (9B - 1)` below `B`. For `B ≡ 10 mod 144` with `32 B = 3^(a+2) q + 5` and `a + 2 ≥ 39`, the two parents close by two labels of the one-family rank. The statement was posed by c-delort.
* For `f = 4` with `h ≤ 49` and for `f = 8` with `h ≤ 51`, the purchase in the quarter-return cut is never affordable at the original parent.
* For sparse Mersenne parents with `27 B + 2 = 2^L`, `L ≥ 199` and `3^53 ∣ 32 B - 5`, both original-Below labels hold, so `P B ↔ P (9B - 1)`.

## Tables of classes

Every class below is a minimal class `k ≡ k₀ mod 2^m` that was not already covered at a smaller depth. In both rows the two arms meet after `m + 4` steps each, and the files after the first record only `m` and `k₀`.

| Row | Depths | Classes | Files |
| --- | --- | --- | --- |
| (2;1,4), `B = 10 + 144 k` | 11 to 16 | 123 | `WholeClassMergers` |
| (2;1,4) | 17 | 164 | `WholeClassMergers17` |
| (2;1,4) | 18 | 366 | `WholeClassMergers18` |
| (2;1,4) | 19 | 790 | `WholeClassMergers19` |
| (2;1,4) | 20 | 1679 | `WholeClassMergers20` |
| (2;1,4) | 21 | 3530 | `WholeClassMergers21A`, `21B` |
| (3;0,3), `B = 91 + 144 k` | 6 to 14 | 320 | `WholeClassMergersRow` |
| (3;0,3) | 15 | 271 | `WholeClassMergersRow303D15` |
| (3;0,3) | 16 | 512 | `WholeClassMergersRow303D16` |
| (3;0,3) | 17 | 954 | `WholeClassMergersRow303D17` |
| (3;0,3) | 18 | 1795 | `WholeClassMergersRow303D18` |

The shallowest classes are also stated by name in `WholeClassFirstMergers`. For example, `row214_point` shows `P 178426 ↔ P 1605833` for every shortcut-invariant `P`, and `178426 = 10 + 144 · 1239` is the first point of the first (2;1,4) class.

## Landed files

All files are in [`lean`](lean). Each one is accepted on the Principia ledger with standard axioms only and no `sorry`.

| File | What it contains |
| --- | --- |
| `WholeClassMergers.lean` | This file defines the affine runner `stepF` and `runF`, proves `runF_sound`, defines `merges`, proves `q_of_merges` and checks the first table of 123 classes. |
| `WholeClassMergers17.lean` to `WholeClassMergers21B.lean` | These files hold one table per depth for the (2;1,4) row, with the classes listed in a `def classes`, checked by `classes_ok` and turned into the equivalence by `classes_q`. |
| `WholeClassMergersRow.lean` | This file generalises the runner to a row `b₀ + s₀ k`, with `mergesRow` and `mergesPair`, and applies it to the (3;0,3) row and to the reduced (3;3,5) pair `35 + 144 k` against `1063 + 4374 k`. |
| `WholeClassMergersRow303D15.lean` to `D18.lean` | These files hold the (3;0,3) tables for depths 15 to 18. |
| `WholeClassFirstMergers.lean` | This file states the shallowest classes of both rows as named theorems. |
| `TernaryTailThirtyNine.lean` | This file proves that a ternary tail of height 39 closes by two labels of the one-family rank. |
| `CarrierNoRoot.lean` | This file proves `carrier_pos` and `carrier_min` without a sign premise on the defect, for words with at least two copies of a contracting word. |
| `Row4955Row196Overlap.lean` | This file proves the arm identities for the overlap of row 4955 and row 196 at `k = 1675348 + 2^20 t`, and the equivalences `Q(B) ↔ Q(C)`. |
| `QuarterReturnFloor.lean` | This file proves the price exclusions for the quarter-return cut, with `W = 1769481`. |
| `SparseMersenneBothArms.lean` | This file proves both original-Below labels on sparse Mersenne parents, with a lower arm of 60 laps and an upper arm of 53 odd inverses. |
| `TowerJumpLevelThree.lean` | This file proves that the tower jump at crests divisible by `3^3` is equivalent to the Collatz conjecture. A certificate of 38 arithmetic progressions sends every index to a smaller one, using the shortcut edges, the free merge and the level-3 jump `F(8u) → F(16u)`, and each move word is checked by the kernel in pieces of at most 40 moves. |
| `TowerJumpLevelFour.lean` | This file proves that the tower jump at crests divisible by `3^4` is equivalent to the Collatz conjecture. The certificate has 539 leaves and about 120,000 moves, so it is written in a compressed form with a substitution table. The checker and its soundness proof are in `TowerJumpLevelFourCore.lean`, and the tree is cut into 22 pieces across `TowerJumpLevelFourPart0.lean` to `TowerJumpLevelFourPart4.lean`, each piece checked by the kernel. |
| `TernaryTowerG0.lean`, `TernaryTowerG1.lean`, `TernaryTowerG2.lean` | These files prove that for g = 0, 1, 2 the comparison `P (3^g w - 1) → P (3^(g+2) w - 1)` for every positive w is equivalent to the Collatz conjecture. This is the forward half of Anton's tower comparison (K). The certificates have 10, 28 and 106 leaves and are each checked by one kernel evaluation. |
| `TernaryExactG0.lean`, `TernaryExactG1.lean` | These files prove the same equivalence when the comparison is only assumed for w not divisible by 3, so that 3^g is the exact power of 3. The certificates have 27 and 81 leaves. |
| `TernaryBackG0.lean` to `TernaryBackG2.lean` | These files prove that the backward half, `P (3^(g+2) w - 1) → P (3^g w - 1)` with `3^g w - 1 > 0`, is also equivalent to the conjecture at g = 0, 1 and 2. The certificates have 6, 20 and 173 leaves. |
| `TernaryTowerLine.lean` | This file gathers the ternary line into one theorem: every landed form of the comparison (K) is equivalent to the conjecture. |
| `TernaryDyadicK9.lean` | This file proves that the forward half at height 0, restricted to w ≡ 1 (mod 512), is still equivalent to the conjecture. The certificate lifts classes with the 4m+1 merge. |
| `ThreeThreshold181817Rank.lean` | This file moves the three tripling thresholds of ThreeSharedEndpointRank to 18, 18 and 17 at the same cap 2^21, re-proves every earlier purchase at the new rank, and states the criterion `residue_agreement_iff_remaining` with the seven raised families (224 height 18, 303 heights 18 to 20, 314 heights 17 to 19) as separate callbacks at full-cap callers. |
| `ThreeThreshold181817Pay224303.lean` | This file pays row 224 height 18 and row 303 heights 18 to 20 at the 18/18/17 rank, using the link theorems of SevenHeightLinks with every helper priced by residueRank below its actual caller. The criterion left has row 314 heights 17 to 19 and the three lower callbacks. |
| `ThreeThreshold181817Pay314.lean` | This file pays row 314 heights 17 to 19 in the same way, so all seven raised families are paid at the unchanged cap. Its `residue_agreement_iff_remaining` leaves only the three lower callbacks: row 224 below 2^18, row 303 below 2^18 and row 314 below 2^17 outside companion 61 and seed. |
| `C2UpperArmFunded.lean` | On the cylinder C_2 (B mod 4096 = 1370, a fixed class mod 3^46, B at least 2^55) the upper value 9B-1 meets a paid start, so on S ∩ C_2 the callback is equivalent to the lower arm alone, `Callback B ↔ Reach B (vB B) (vOne B)`, and `Funded B B` gives the callback. |
| `C2UpperArmTernary.lean` | The same result with the 2-adic condition and the size bound removed: for every B in the ternary class B ≡ 4420194274843909107949 mod 3^46, the value 9B-1 is funded, and on S the callback is the lower arm alone. The class is 4096 times denser than C_2. |
| `LinkHelperWords.lean` | Extends the link-rule helper certificates with two backward letters, D (doubling) and R ((2n-1)/3), and certifies 20 more whole classes v = v0 + 2^p t. `link_on_uncovered` reduces the link rule to the values covered by none of the 17 old classes and none of the 20 new ones. |
| `LinkHelperWordsDepth12.lean` | 411 more word certificates found by an independent search over every class with p up to 12. With the 37 earlier classes they cover 33.5% of the residues mod 2^12 (up from 1.6%), and `link_on_uncovered` reduces the link rule to the remaining classes. |
| `LinkHelperWordsDepth13.lean` | 250 more word certificates at depth 13. All 698 certified classes cover 36.6% of the residues mod 2^13. |
| `LinkHelperWordsDepth14.lean` | 392 more word certificates at depth 14. All 1090 certified classes cover 39.0% of the residues mod 2^14. |
| `LinkTwoPowerShift.lean` | One shortcut step on both sides gives G(2u) ⟺ G(3u), so G(2^k u) ⟺ G(3^k u). This is why classes of high 2-adic valuation cannot be closed by helpers below v. |
| `LinkHelperWordsDepth15.lean` | 679 more word certificates at depth 15. All 1769 certified classes cover 41.1% of the residues mod 2^15. |
| `Return214Below.lean` | For k ≡ 1206 mod 124416, the (2;1,4) comparison at B = 10+144k follows from the same comparison at a smaller (2;1,4) parent c with c/B = 3/32, using no other profile. |
| `PairInvariant.lean` | A computable state (a, b, D) with 3^a T^j(9x-1) = 3^b T^j(x) + D, and the one-helper criterion: a meet word with states equal up to a power of 3 proves P B ↔ P (9B-1). |
| `Return214Cyl182.lean` | On the whole 2-adic cylinder k ≡ 182 mod 512, the (2;1,4) comparison at B = 10+144k follows from the same comparison at c = 9370+6912t < B (ratio 3/32), using no other profile. |
| `Return214Cylinders.lean` | Fourteen 2-adic cylinders of k (three mod 512, eleven mod 2048) on which the (2;1,4) comparison at B = 10+144k follows from the same comparison at one smaller parent only. On k ≡ 1239 mod 2048 it holds outright with no gate. |
| `Return214Free.lean` | On five 2-adic cylinders k ≡ 1076, 2775, 3799, 6871, 7639 mod 8192, the (2;1,4) comparison at B = 10+144k holds outright, with no hypothesis at any other parent. |
| `Return214Free16k.lean` | On twelve more 2-adic cylinders mod 16384, the (2;1,4) comparison at B = 10+144k holds outright, with no hypothesis at any other parent. |
| `AffineWord.lean` | A verified checker for Collatz move words on affine forms a+bt. `run_sound` proves once that a word which runs to completion gives an equivalence for every t, and `q_of_words` turns two meeting words into a (2;1,4) comparison checked by `decide`. |
| `Return214Free32k.lean` | 33 more gate-free (2;1,4) cylinders mod 32768, each proved in one line with `AffineWord.q_of_words`. With the earlier files this lands all 93 gate-free classes mod 32768 found by the depth-26 search (about 0.28% of k). |
| `Return214Free128k.lean` | 14 more gate-free (2;1,4) cylinders mod 131072, checked with `AffineWord`. The gate-free share levels off near 0.29% of k. |
| `AffineGate.lean` | Extends `AffineWord` with gate moves through smaller (2;1,4) parents. `q_of_gwords` gives Q on an affine family from Q at the gate parents, and `gates_below` checks by `decide` that every gate parent is a (2;1,4) parent below the target. |
| `Return214Gated8k.lean` | All 140 (2;1,4) return classes mod 8192 as gated certificates, checked at once by `decide`. `q_of_cert` gives Q on each class from Q at smaller (2;1,4) parents, and `gates_of_cert` proves those parents are below the target. About 1.7% of k. |

## Other folders

* [`drafts`](drafts) holds my working sources. The folder `fam` has the table builders and final files, the folders `cut`, `sparse`, `m303` and `helper` hold the sources behind the single-purpose files, and `fam/unlanded` holds deeper tables that I generated but did not land: depths 22 and 23 for (2;1,4) and depths 19 to 21 for (3;0,3).
* [`tools/gen.py`](tools/gen.py) splits a census of classes into Lean files of about 16 KB each. It reads two census files, `f26.txt` for (2;1,4) and `f91.txt` for (3;0,3), which were scratch data and are not part of this repository.

The folder `drafts/level` holds the certificate search for the tower jump (`exact.py`), the found trees for levels 3 and 4, and the generators. `gen4.py` writes a compressed form of the certificate, in which a substitution table shortens the move words, and its level-4 output `L4c.lean` checks locally in about four minutes with only the standard axioms. Principia's source limit is 100,000 characters, so the landed version splits that file into a core and five part files.

## How the work was organised

The aim was to land as many correct theorems as possible under a fixed set of rules.

* Every file is free of `sorry` and uses the standard axioms only.
* A statement is never weakened to make a proof pass.
* A file is never landed under a name that someone else already holds.
* Large products are generalised before a call to `omega`, so that `omega` sees one atom and not a huge power.
* Tables are checked with `decide +kernel`, and the longer ones are split into files of about 16 KB.
* The local machine ran one Lean process at a time with memory checked first, and the server was given at most six queued checks.

## Building

The files import modules from the Principia project, for example `Collatz.Ledger.MixedResiduesMore`, so they build only inside that project's Lean workspace. Each file is placed at `Collatz/Community/Ledger/<Name>.lean`, and the platform's build server checks it against Mathlib. For a local check, a stub header with `import Mathlib` and the definition of `shortcutStep` is enough for the table files.

```bash
lake env lean Collatz/Community/Ledger/WholeClassMergers.lean
```

## Credits

* The [Principia](https://principia-math.com) team, for the platform, the build server and the structure of the project.
* Everyone who contributes to the Collatz Conjecture project. The one-family reduction, the tripling routes and the `Collatz.Ledger` modules that these files import are their work, and c-delort posed the height-39 statement.
* Mathlib and the Lean 4 community.

## Licence

My files are released under the MIT licence, see [`LICENSE`](LICENSE). Material from other contributors stays under their own terms and is not copied here.
