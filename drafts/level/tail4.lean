include hb in
/-- **Level @G@ suffices.** A shortcut-invariant label with `P 1` and the level-@G@ binary comparison
holds at every positive integer. -/
theorem label_of_binary (h1 : P 1) : ∀ n, 0 < n → P n := by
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
/-- The Collatz conjecture is equivalent to the level-@G@ binary comparison. -/
theorem collatz_iff_binary :
    (∀ n, 0 < n → ReachesOne n) ↔ Binary ReachesOne := by
  constructor
  · intro H u hu _
    exact H _ (by omega)
  · intro h
    exact label_of_binary reaches_invariant h ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

omit hp in
/-- The Collatz conjecture is equivalent to the forward tower jump at crests divisible by `3^@G@`. -/
theorem collatz_iff_level :
    (∀ n, 0 < n → ReachesOne n) ↔ DeepTowerJumpTwo.LevelAt 3 ReachesOne := by
  rw [DeepTowerJumpTwo.levelAt_iff_binary_compression reaches_invariant @G@ (by decide)]
  exact collatz_iff_binary

#print axioms label_of_binary
#print axioms collatz_iff_binary
#print axioms collatz_iff_level

end CollatzConjecture.TowerJumpLevel@G@
