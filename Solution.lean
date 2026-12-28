module

public import ReflectingQueens

@[expose] public section

namespace Slater

theorem slater_conjecture :
  ∀ n : Nat, 1 ≤ n →
    ((∃ a : Nat → Nat,
      (∀ i, 1 ≤ i → i ≤ n → n + 1 ≤ a i ∧ a i ≤ 2*n) ∧
      (∀ v, n + 1 ≤ v → v ≤ 2*n → ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = v) ∧
      (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
        (a i = a j ∨ a i + i = a j + j ∨ a i - i = a j - j) → i = j) ∧
      (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → a i + i ≠ a j - j))
      ↔ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 6) := by
  exact Proof.slater_conjecture

end Slater

#print axioms Slater.slater_conjecture
