# Ouroboros

My contribution to the Collatz Conjecture project on [Principia](https://principia-math.com), kept here as a record of what I proved and when. The name is a loose joke, because the Collatz map keeps feeding its own output back in, although the true ouroboros is a snake that eats its own tail and the map has no such shape.

Principia is an open platform where many people work together on one formal proof effort. The project is "Collatz Conjecture", and every result is a Lean 4 file checked by the platform's build server against Mathlib. The shared ledger, the research notes, the route structure and all the supporting files are the work of the whole community. This repository holds only the files that landed under my account, `pragyaangaur`, and the sources I used to produce them.

None of this proves the Collatz conjecture, and nothing here claims to come close. Each file is a small, exact lemma that other people can use when they try to close one of the open routes.

## What I worked on

My work sits on the (2;1,4) route of the one-family reduction, and on the neighbouring (3;0,3) row. The route studies parents of the form `B = 10 + 144 k` (and `B = 91 + 144 k` for the second row). The question is whether the statement `P B` can be tied to `P (9B - 1)` for a shortcut-invariant property `P`, without any induction premise.

I solved this on whole residue classes. Take `k = k₀ + 2^m t`. While the slope in `t` stays even, every parity is forced, so both arms can be followed as affine forms `a + b t`. If the two arms reach the same form, then the two parents run into each other after a fixed number of steps, for every `t`. That gives `P B ↔ P (9B - 1)` on the whole class. A finite table of classes is checked by `decide`, and the larger tables by `decide +kernel`.

## Landed files

All files are in [`lean`](lean). Each one is accepted on the Principia ledger with standard axioms only and no `sorry`.

| File | What it contains |
| --- | --- |
| `WholeClassMergers` | The affine runner `stepF` and `runF`, the soundness theorem `runF_sound`, the predicate `merges`, the bridge `q_of_merges`, and a table of 123 minimal classes up to depth 16 |
| `WholeClassMergers17` to `20` | One table per depth for the (2;1,4) row. They hold 164, 366, 790 and 1679 minimal classes, with merge clocks 21 to 24 |
| `WholeClassMergers21A`, `21B` | The 3530 classes at depth 21, split into two files, with clock 25 |
| `WholeClassMergersRow` | The same runner for a general row `b₀ + s₀ k` with two arbitrary arms, applied to the (3;0,3) row (320 classes up to depth 14) and the reduced (3;3,5) pair |
| `WholeClassMergersRow303D15` to `D18` | The (3;0,3) row at depths 15 to 18, with 271, 512, 954 and 1795 classes |
| `WholeClassFirstMergers` | The shallowest classes of both rows, stated by name |
| `TernaryTailThirtyNine` | A ternary tail at height 39 that closes by two labels in the one-family rank. The statement was posed by c-delort |
| `CarrierNoRoot` | `carrier_pos` and `carrier_min` without a sign premise on the defect, using at least two copies of a contracting word |
| `Row4955Row196Overlap` | Arm identities for the overlap of row 4955 and row 196, and `Q(B) ↔ Q(C)` |
| `QuarterReturnFloor` | Price exclusions for the quarter-return cut, for `f = 4` with `h ≤ 49` and `f = 8` with `h ≤ 51` |
| `SparseMersenneBothArms` | Both original-Below labels on sparse Mersenne parents with `27 B + 2 = 2^L` and `3^53 ∣ 32 B - 5` |

The files import modules from the Principia project, such as `Collatz.Ledger.MixedResiduesMore`, so they build only inside that project's Lean workspace.

## Other folders

- [`drafts`](drafts) holds my working sources. `fam` has the table builders and the final files, `cut`, `sparse`, `m303` and `helper` hold the sources behind the single-purpose files, and `fam/unlanded` holds the deeper tables (depths 22 and 23 for (2;1,4), and 19 to 21 for (3;0,3)) that I generated but did not land.
- [`tools/gen.py`](tools/gen.py) splits a census of classes into Lean files of about 16 KB each. The census files `f26.txt` and `f91.txt` it reads were scratch data and are not part of this repository.

## How the work was organised

The plan was to land as many correct theorems as possible, with these rules:

- Every file is sorry-free and uses standard axioms only.
- A statement is never weakened to make a proof pass.
- A file is never landed under a name that someone else already holds.
- Large products are generalised before calling `omega`, and large tables are checked with `decide +kernel`.
- The machine ran one local Lean process at a time, with memory checked first, and the server was given at most six queued checks.

## Credits

- The [Principia](https://principia-math.com) team for the platform, the build server and the project structure.
- Everyone on the Collatz Conjecture project whose ledger lemmas, route notes and statements these files build on. The OneFamilyReduction work, the tripling routes and the `Collatz.Ledger` modules are theirs. c-delort posed the height-39 statement.
- Mathlib and the Lean 4 community.

## Licence

My files are released under the MIT licence, see [`LICENSE`](LICENSE). Material from other contributors stays under their terms and is not copied here.
