module

@[expose] public section

/-!
# Slater's pairing problem

Rows start at one.  A cell (i,y) represents the pair (i,n+y).
The two labels are the actual sum and the positive difference.
-/
namespace Slater

def Solution (n : Nat) : Prop :=
  ∃ a : Nat → Nat,
    (∀ i, 1 ≤ i → i ≤ n → n + 1 ≤ a i ∧ a i ≤ 2*n) ∧
    (∀ v, n + 1 ≤ v → v ≤ 2*n → ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = v) ∧
    (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
      (a i = a j ∨ a i + i = a j + j ∨ a i - i = a j - j) → i = j) ∧
    (∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → a i + i ≠ a j - j)

abbrev Cell := Nat × Nat

def plus (n : Nat) (p : Cell) := n + p.2 + p.1
def minus (n : Nat) (p : Cell) := n + p.2 - p.1

def OnBoard (n : Nat) (p : Cell) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n

def Safe (n : Nat) (p q : Cell) : Prop :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ plus n p ≠ plus n q ∧ minus n p ≠ minus n q ∧
    plus n p ≠ minus n q ∧ minus n p ≠ plus n q

structure Placement (n : Nat) (ps : List Cell) : Prop where
  size : ps.length = n
  bounded : ∀ p ∈ ps, OnBoard n p
  separate : ps.Pairwise (Safe n)

theorem Safe.symm {p q : Cell} {n : Nat} (h : Safe n p q) : Safe n q p := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄, Ne.symm h₆, Ne.symm h₅⟩

private theorem compareCells {ps : List Cell} {n : Nat} (pw : ps.Pairwise (Safe n))
    {p q : Cell} (hp : p ∈ ps) (hq : q ∈ ps) : p = q ∨ Safe n p q := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    obtain ⟨left, right⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp hp with rfl | hp₁ <;> rcases List.mem_cons.mp hq with rfl | hq₁
    · exact Or.inl rfl
    · exact Or.inr (left _ hq₁)
    · exact Or.inr (left _ hp₁).symm
    · exact ih right hp₁ hq₁

private theorem exhaust {n : Nat} {L : List Nat} (len : L.length = n)
    (nd : L.Nodup) (bound : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n)
    (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ n) : i ∈ L := by
  by_cases yes : i ∈ L
  · exact yes
  have longer := List.nodup_cons.mpr ⟨yes, nd⟩
  have sub : i :: L ⊆ List.range' 1 n := by
    intro x hx
    have lim : 1 ≤ x ∧ x ≤ n := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hi, hi'⟩
      · exact bound _ hx
    apply List.mem_range'.mpr
    exact ⟨x-1, by omega, by omega⟩
  have h := longer.length_le_of_subset sub
  rw [List.length_cons, List.length_range', len] at h
  omega

theorem Placement.solution {n : Nat} {ps : List Cell} (h : Placement n ps) : Solution n := by
  have full (f : Cell → Nat) (proj : ∀ p q, Safe n p q → f p ≠ f q)
      (lim : ∀ p, OnBoard n p → 1 ≤ f p ∧ f p ≤ n)
      (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) : ∃ p ∈ ps, f p = i := by
    apply List.mem_map.mp
    apply exhaust (by rw [List.length_map, h.size]) _ _ i lo hi
    · apply List.pairwise_map.mpr
      exact h.separate.imp (fun {a b} => proj a b)
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact lim p (h.bounded p hp)
  have rows (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) : ∃ y, (i,y) ∈ ps := by
    obtain ⟨⟨x,y⟩, mem, eq⟩ :=
      full Prod.fst (fun _ _ t => t.1) (fun _ t => ⟨t.1,t.2.1⟩) i lo hi
    change x = i at eq
    subst x
    exact ⟨y,mem⟩
  let col (i : Nat) := if z : 1 ≤ i ∧ i ≤ n then
      Classical.choose (rows i z.1 z.2) else 0
  have mem (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) : (i, col i) ∈ ps := by
    dsimp only [col]
    rw [dite_eq_left (show 1 ≤ i ∧ i ≤ n from ⟨lo, hi⟩)]
    exact Classical.choose_spec (rows i lo hi)
  refine ⟨fun i => n + col i, ?_, ?_, ?_, ?_⟩
  · intro i lo hi
    change n + 1 ≤ n + col i ∧ n + col i ≤ 2*n
    have b := (h.bounded _ (mem i lo hi)).2.2
    change 1 ≤ col i ∧ col i ≤ n at b
    omega
  · intro v hv hv'
    obtain ⟨⟨i,y⟩, p, eq⟩ :=
      full Prod.snd (fun _ _ t => t.2.1) (fun _ t => t.2.2) (v-n) (by omega) (by omega)
    change y = v-n at eq
    have b := h.bounded _ p
    refine ⟨i,b.1,b.2.1,?_⟩
    change n + col i = v
    rcases compareCells h.separate (mem i b.1 b.2.1) p with a | a
    · have e : col i = y := congrArg Prod.snd a
      omega
    · exact (a.1 rfl).elim
  · intro i j hi hi' hj hj' conflict
    rcases compareCells h.separate (mem i hi hi') (mem j hj hj') with a | a
    · exact congrArg Prod.fst a
    · rcases conflict with eq | eq | eq
      · exact (a.2.1 (Nat.add_left_cancel eq)).elim
      · exact (a.2.2.1 eq).elim
      · exact (a.2.2.2.1 eq).elim
  · intro i j hi hi' hj hj'
    rcases compareCells h.separate (mem i hi hi') (mem j hj hj') with a | a
    · have e : i = j := congrArg Prod.fst a
      subst j
      omega
    · exact a.2.2.2.2.1

end Slater
