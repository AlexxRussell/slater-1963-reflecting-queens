module

@[expose] public section

/-!
# Slater's pairing problem

Each i between 1 and n is paired with a value a i in the second half of
the interval from 1 to 2n. Values outside the first half of the domain are
irrelevant. Every difference a i - i is positive by the range condition.
-/

namespace Slater

/-- A bijective pairing with all sums and positive differences pairwise
distinct exists exactly for positive orders other than 2, 3 and 6. The last
condition rules out a sum coinciding with any difference. -/
theorem slater_conjecture :
  ∀ n : Nat, 1 ≤ n →
    ((∃ a : Nat → Nat,
      (∀ i, 1 ≤ i → i ≤ n → n + 1 ≤ a i ∧ a i ≤ 2*n) ∧
      (∀ v, n + 1 ≤ v → v ≤ 2*n → ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = v) ∧
      (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
        (a i = a j ∨ a i + i = a j + j ∨ a i - i = a j - j) → i = j) ∧
      (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → a i + i ≠ a j - j))
      ↔ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 6) := by
  sorry

end Slater
