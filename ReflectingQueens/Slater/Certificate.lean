module

public import ReflectingQueens.Slater.Run

@[expose] public section

/-!
# From finite Boolean checks to an unbounded set of positive orders
-/
namespace Slater

def allPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (p x) && allPairs p xs

theorem pairwise_of_all {α : Type} {p : α → α → Bool} {L : List α}
    (h : allPairs p L) : L.Pairwise (fun x y => p x y = true) := by
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    rw [allPairs, Bool.and_eq_true] at h
    exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp h.1, ih h.2⟩

def total (f : Run → Nat) : List Run → Nat
  | [] => 0
  | r :: rs => f r + total f rs

def certify (m : Nat) (rs : List Run) : Bool :=
  total Run.len rs == m && total Run.add rs == 36 &&
  rs.all (Run.good m) && allPairs Run.compatible rs

def expand (rs : List Run) (k : Nat) := rs.flatMap (fun r => r.cells k)

theorem count (rs : List Run) (k : Nat) :
    (expand rs k).length = total Run.len rs + total Run.add rs*k := by
  induction rs with
  | nil => simp [expand, total]
  | cons r rs ih =>
    change (r.cells k ++ expand rs k).length = _
    rw [List.length_append, ih]
    simp only [Run.cells, List.length_map, List.length_range, total, Nat.add_mul]
    omega

theorem certified {m : Nat} {rs : List Run} (h : certify m rs) (k : Nat) :
    Placement (m+36*k) (expand rs k) := by
  simp only [certify, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨len, add⟩, lines⟩, pairs⟩ := h
  have good := List.all_eq_true.mp lines
  constructor
  · rw [count, len, add]
  · intro p hp
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, hj, rfl⟩ := Run.bound hm
    exact Run.within (good _ hr) hj
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun r hr => Run.single (good r hr) k, ?_⟩
    apply (pairwise_of_all pairs).imp_of_mem
    intro r u hr hu pair x hx y hy
    exact Run.cross (good r hr) (good u hu) pair hx hy

theorem from_family {m : Nat} {rs : List Run} (h : certify m rs) (k : Nat) :
    Solution (m+36*k) :=
  (certified h k).solution

def testCell (n : Nat) (p : Cell) : Bool :=
  decide (1 ≤ p.1) && decide (p.1 ≤ n) && decide (1 ≤ p.2) && decide (p.2 ≤ n)

def compare (n : Nat) (p q : Cell) : Bool :=
  p.1 != q.1 && p.2 != q.2 && plus n p != plus n q && minus n p != minus n q &&
    plus n p != minus n q && minus n p != plus n q

def testBoard (n : Nat) (ps : List Cell) : Bool :=
  ps.length == n && ps.all (testCell n) && allPairs (compare n) ps

theorem witnessed {n : Nat} {ps : List Cell} (h : testBoard n ps) : Solution n := by
  simp only [testBoard, Bool.and_eq_true, beq_iff_eq] at h
  refine Placement.solution (ps := ps) ⟨h.1.1, ?_, ?_⟩
  · intro p hp
    have t := List.all_eq_true.mp h.1.2 p hp
    simp only [testCell, Bool.and_eq_true, decide_eq_true_eq] at t
    exact ⟨t.1.1.1,t.1.1.2,t.1.2,t.2⟩
  · apply (pairwise_of_all h.2).imp
    intro a b safe
    simp only [compare, Bool.and_eq_true, bne_iff_ne] at safe
    exact ⟨safe.1.1.1.1.1, safe.1.1.1.1.2, safe.1.1.1.2, safe.1.1.2, safe.1.2, safe.2⟩

end Slater
