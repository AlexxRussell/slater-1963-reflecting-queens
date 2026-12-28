module

public import ReflectingQueens.Slater.Board

@[expose] public section

/-!
# Impossibility at 2, 3 and 6

Enumerate possible partners in descending order of the smaller member i.
The entries carried in the list use the actual larger partner, with no
translation. The completeness direction suffices for proving nonexistence.
-/
namespace Slater

def extendsList (i v : Nat) (later : List (Nat × Nat)) : Bool :=
  later.all fun p =>
    v != p.2 && v+i != p.2+p.1 && v-i != p.2-p.1 && v+i != p.2-p.1 && v-i != p.2+p.1

def search (n : Nat) : Nat → List (Nat × Nat) → Bool
  | 0, _ => true
  | i+1, later =>
    (List.range' (n+1) n).any fun v =>
      extendsList (i+1) v later && search n i ((i+1,v) :: later)

theorem complete {n : Nat} (h : Solution n) : search n n [] := by
  obtain ⟨a, bounds, _, same, mixed⟩ := h
  have aux (i : Nat) (le : i ≤ n) (later : List (Nat × Nat))
      (known : ∀ p ∈ later, i < p.1 ∧ p.1 ≤ n ∧ p.2 = a p.1) :
      search n i later = true := by
    induction i generalizing later with
    | zero => rfl
    | succ i ih =>
      rw [search]
      apply List.any_eq_true.mpr
      obtain ⟨lo, hi⟩ := bounds (i+1) (by omega) le
      refine ⟨a (i+1), List.mem_range'.mpr ⟨a (i+1)-(n+1), by omega, by omega⟩, ?_⟩
      rw [Bool.and_eq_true]
      constructor
      · apply List.all_eq_true.mpr
        intro p hp
        obtain ⟨lt, top, eq⟩ := known _ hp
        have s := same (i+1) p.1 (by omega) le (by omega) top
        have ne := Nat.ne_of_lt lt
        simp only [eq, Bool.and_eq_true, bne_iff_ne]
        exact ⟨⟨⟨⟨fun e => ne (s (.inl e)), fun e => ne (s (.inr (.inl e)))⟩,
          fun e => ne (s (.inr (.inr e)))⟩, mixed _ _ (by omega) le (by omega) top⟩,
          Ne.symm (mixed _ _ (by omega) top (by omega) le)⟩
      · apply ih (by omega)
        intro p hp
        rcases List.mem_cons.mp hp with rfl | mem
        · exact ⟨Nat.lt_succ_self _, le, rfl⟩
        · obtain ⟨lt, top, eq⟩ := known _ mem
          exact ⟨by omega, top, eq⟩
  exact aux n (Nat.le_refl n) [] (by simp)

theorem noTwo : ¬Solution 2 := fun h => (by decide +kernel : search 2 2 [] ≠ true) (complete h)
theorem noThree : ¬Solution 3 := fun h => (by decide +kernel : search 3 3 [] ≠ true) (complete h)
theorem noSix : ¬Solution 6 := fun h => (by decide +kernel : search 6 6 [] ≠ true) (complete h)

end Slater
