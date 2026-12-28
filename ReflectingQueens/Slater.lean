module

public import ReflectingQueens.Slater.Exclusions
public import ReflectingQueens.Slater.Witnesses
public import ReflectingQueens.Slater.Families60
public import ReflectingQueens.Slater.Families66
public import ReflectingQueens.Slater.Families72
public import ReflectingQueens.Slater.Families78
public import ReflectingQueens.Slater.Families84
public import ReflectingQueens.Slater.Families90

@[expose] public section

/-!
# Slater's conjecture

Each of the 36 large certificates proves the entire arithmetic progression,
starting at a different representative in [60,95]. The final theorem is
stated directly with the two halves and both signs.
-/
namespace Slater

private theorem block0 {n : Nat} (a : 1 ≤ n) (b : n < 12)
    (h₂ : n ≠ 2) (h₃ : n ≠ 3) (h₆ : n ≠ 6) :
    Solution n := by
  have which : n = 1 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact board1
  · exact board4
  · exact board5
  · exact board7
  · exact board8
  · exact board9
  · exact board10
  · exact board11

private theorem block12 {n : Nat} (a : 12 ≤ n) (b : n < 24) :
    Solution n := by
  have which : n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact board12
  · exact board13
  · exact board14
  · exact board15
  · exact board16
  · exact board17
  · exact board18
  · exact board19
  · exact board20
  · exact board21
  · exact board22
  · exact board23

private theorem block24 {n : Nat} (a : 24 ≤ n) (b : n < 36) :
    Solution n := by
  have which : n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact board24
  · exact board25
  · exact board26
  · exact board27
  · exact board28
  · exact board29
  · exact board30
  · exact board31
  · exact board32
  · exact board33
  · exact board34
  · exact board35

private theorem block36 {n : Nat} (a : 36 ≤ n) (b : n < 48) :
    Solution n := by
  have which : n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact board36
  · exact board37
  · exact board38
  · exact board39
  · exact board40
  · exact board41
  · exact board42
  · exact board43
  · exact board44
  · exact board45
  · exact board46
  · exact board47

private theorem block48 {n : Nat} (a : 48 ≤ n) (b : n < 60) :
    Solution n := by
  have which : n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact board48
  · exact board49
  · exact board50
  · exact board51
  · exact board52
  · exact board53
  · exact board54
  · exact board55
  · exact board56
  · exact board57
  · exact board58
  · exact board59

private theorem block60 {n : Nat} (k : Nat) (a : 60 ≤ n) (b : n < 72) :
    Solution (n+36*k) := by
  have which : n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family60 k
  · exact family61 k
  · exact family62 k
  · exact family63 k
  · exact family64 k
  · exact family65 k
  · exact family66 k
  · exact family67 k
  · exact family68 k
  · exact family69 k
  · exact family70 k
  · exact family71 k

private theorem block72 {n : Nat} (k : Nat) (a : 72 ≤ n) (b : n < 84) :
    Solution (n+36*k) := by
  have which : n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨ n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family72 k
  · exact family73 k
  · exact family74 k
  · exact family75 k
  · exact family76 k
  · exact family77 k
  · exact family78 k
  · exact family79 k
  · exact family80 k
  · exact family81 k
  · exact family82 k
  · exact family83 k

private theorem block84 {n : Nat} (k : Nat) (a : 84 ≤ n) (b : n < 96) :
    Solution (n+36*k) := by
  have which : n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨ n = 88 ∨ n = 89 ∨ n = 90 ∨ n = 91 ∨ n = 92 ∨ n = 93 ∨ n = 94 ∨ n = 95 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family84 k
  · exact family85 k
  · exact family86 k
  · exact family87 k
  · exact family88 k
  · exact family89 k
  · exact family90 k
  · exact family91 k
  · exact family92 k
  · exact family93 k
  · exact family94 k
  · exact family95 k

theorem large {n : Nat} (hn : 60 ≤ n) : Solution n := by
  let k := (n-60)/36
  let m := 60 + (n-60)%36
  have a : 60 ≤ m := by unfold m; omega
  have b : m < 96 := by unfold m; omega
  have eq : n = m+36*k := by unfold m k; omega
  suffices out : Solution (m+36*k) by exact eq.symm ▸ out
  by_cases h : m < 72
  · exact block60 k a h
  by_cases g : m < 84
  · exact block72 k (by omega) g
  exact block84 k (by omega) b

theorem classification (n : Nat) (hn : 1 ≤ n) :
    Solution n ↔ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 6 := by
  constructor
  · intro h
    exact ⟨fun e => noTwo (e ▸ h), fun e => noThree (e ▸ h), fun e => noSix (e ▸ h)⟩
  · rintro ⟨two, three, six⟩
    by_cases a : n < 12
    · exact block0 hn a two three six
    by_cases b : n < 24
    · exact block12 (by omega) b
    by_cases c : n < 36
    · exact block24 (by omega) c
    by_cases d : n < 48
    · exact block36 (by omega) d
    by_cases e : n < 60
    · exact block48 (by omega) e
    exact large (by omega)

/-- The two signed labels of every pair are distinct across the whole matching. -/
theorem Proof.slater_conjecture :
    ∀ n : Nat, 1 ≤ n →
      ((∃ a : Nat → Nat,
        (∀ i, 1 ≤ i → i ≤ n → n + 1 ≤ a i ∧ a i ≤ 2*n) ∧
        (∀ v, n + 1 ≤ v → v ≤ 2*n → ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = v) ∧
        (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
          (a i = a j ∨ a i + i = a j + j ∨ a i - i = a j - j) → i = j) ∧
        (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → a i + i ≠ a j - j))
        ↔ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 6) :=
  classification

end Slater
