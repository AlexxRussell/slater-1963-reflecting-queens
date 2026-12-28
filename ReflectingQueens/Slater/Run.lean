module

public import ReflectingQueens.Slater.Board
public import ReflectingQueens.Slater.Line

@[expose] public section

/-!
# Certified runs

All four projections are supplied as data. A finite check of the initial
values, rates of change and signed steps proves the two label identities
for all k. No facts about the table generator enter the proof.
-/
namespace Slater

namespace Line

def zero : Line := ⟨0,0,0,false⟩

def fits (m f t : Nat) (x : Line) : Bool :=
  decide (1 ≤ x.low) && decide ((x.band f t).hi ≤ m) && decide ((x.band f t).grow ≤ 36)

theorem bounded {m f t k j : Nat} {x : Line} (h : x.fits m f t)
    (hj : j ≤ f-1 + t*k) : 1 ≤ x.val f t k j ∧ x.val f t k j ≤ m + 36*k := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  have aux := x.contains hj
  exact ⟨Nat.le_trans h.1.1 (Nat.le_trans (Nat.le_add_right _ _) aux.1),
    Nat.le_trans aux.2.1 (Nat.add_le_add h.1.2 (Nat.mul_le_mul_right k h.2))⟩

def balance (m f t : Nat) (a b c d : Line) : Bool :=
  a.start f + b.start f == m + c.start f + d.start f &&
  a.rate t + b.rate t == 36 + c.rate t + d.rate t &&
  a.up + b.up + c.down + d.down == a.down + b.down + c.up + d.up

theorem balanced {m f t k j : Nat} {a b c d : Line} (h : balance m f t a b c d)
    (hj : j ≤ f-1 + t*k) :
    a.val f t k j + b.val f t k j = m + 36*k + c.val f t k j + d.val f t k j := by
  simp only [balance, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨e₀, e₁⟩, e₂⟩ := h
  have s := congrArg (fun x => x*k) e₁
  have u := congrArg (fun x => x*j) e₂
  simp only [Nat.add_mul] at s u
  have ha := a.affine hj
  have hb := b.affine hj
  have hc := c.affine hj
  have hd := d.affine hj
  omega

theorem zero_val (f t k j : Nat) : zero.val f t k j = 0 := by
  simp [zero, val]

def strict (f t : Nat) (a : Line) : Bool :=
  decide (0 < a.stride) || (f == 1 && t == 0)

theorem strict_iff {f t : Nat} {a : Line} (h : a.strict f t) :
    0 < a.stride ∨ (f = 1 ∧ t = 0) := by
  simpa only [strict, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using h

end Line

structure Run where
  len : Nat
  add : Nat
  x : Line
  y : Line
  s : Line
  d : Line

namespace Run

def endIndex (r : Run) (k : Nat) := r.len-1 + r.add*k
def span (r : Run) (a : Line) := a.band r.len r.add
def readAt (r : Run) (k j : Nat) (a : Line) := a.val r.len r.add k j
def cell (r : Run) (k j : Nat) : Cell := (r.readAt k j r.x, r.readAt k j r.y)
def cells (r : Run) (k : Nat) : List Cell :=
  (List.range (r.len + r.add*k)).map (r.cell k)

def good (m : Nat) (r : Run) : Bool :=
  (r.x.fits m r.len r.add && r.y.fits m r.len r.add) &&
  (Line.balance m r.len r.add r.s Line.zero r.y r.x &&
   Line.balance m r.len r.add r.d r.x r.y Line.zero) &&
  ((r.x.strict r.len r.add && r.y.strict r.len r.add) &&
   (r.s.strict r.len r.add && r.d.strict r.len r.add)) &&
  Band.apart 3 (r.span r.s) (r.span r.d)

def compatible (r u : Run) : Bool :=
  (Band.apart 2 (r.span r.x) (u.span u.x) && Band.apart 2 (r.span r.y) (u.span u.y)) &&
  (Band.apart 3 (r.span r.s) (u.span u.s) && Band.apart 3 (r.span r.d) (u.span u.d)) &&
  (Band.apart 3 (r.span r.s) (u.span u.d) && Band.apart 3 (r.span r.d) (u.span u.s))

variable {m k i j : Nat} {r u : Run}

theorem bound {p : Cell} (mem : p ∈ r.cells k) :
    ∃ j, j ≤ r.endIndex k ∧ r.cell k j = p := by
  obtain ⟨j, hj, e⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hj
  exact ⟨j, by unfold endIndex; omega, e⟩

theorem within (h : r.good m) (hj : j ≤ r.endIndex k) :
    OnBoard (m+36*k) (r.cell k j) := by
  simp only [good, Bool.and_eq_true] at h
  have a := Line.bounded h.1.1.1.1 hj
  have b := Line.bounded h.1.1.1.2 hj
  exact ⟨a.1,a.2,b⟩

theorem labels (h : r.good m) (hj : j ≤ r.endIndex k) :
    plus (m+36*k) (r.cell k j) = r.readAt k j r.s ∧
    minus (m+36*k) (r.cell k j) = r.readAt k j r.d := by
  simp only [good, Bool.and_eq_true] at h
  have a := Line.balanced h.1.1.2.1 hj
  have b := Line.balanced h.1.1.2.2 hj
  rw [Line.zero_val,Nat.add_zero] at a b
  exact ⟨a.symm, by unfold minus cell readAt; dsimp only; omega⟩

theorem apartSelf (h : r.good m) (hi : i ≤ r.endIndex k) (hj : j ≤ r.endIndex k)
    (ne : i ≠ j) : Safe (m+36*k) (r.cell k i) (r.cell k j) := by
  unfold Safe
  rw [(labels h hi).1, (labels h hj).1, (labels h hi).2, (labels h hj).2]
  simp only [good, Bool.and_eq_true] at h
  have st := h.1.2
  exact ⟨fun e => ne (r.x.injective hi hj (Line.strict_iff st.1.1) e),
    fun e => ne (r.y.injective hi hj (Line.strict_iff st.1.2) e),
    fun e => ne (r.s.injective hi hj (Line.strict_iff st.2.1) e),
    fun e => ne (r.d.injective hi hj (Line.strict_iff st.2.2) e),
    Band.separate (r.s.contains hi) (r.d.contains hj) h.2,
    Ne.symm (Band.separate (r.s.contains hj) (r.d.contains hi) h.2)⟩

theorem single (h : r.good m) (k : Nat) : (r.cells k).Pairwise (Safe (m+36*k)) := by
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp_of_mem
  intro i j hi hj ne
  have si := List.mem_range.mp hi
  have sj := List.mem_range.mp hj
  exact apartSelf h (by unfold endIndex; omega) (by unfold endIndex; omega) ne

theorem cross (h : r.good m) (g : u.good m) (c : r.compatible u)
    {p q : Cell} (hp : p ∈ r.cells k) (hq : q ∈ u.cells k) : Safe (m+36*k) p q := by
  obtain ⟨i, hi, rfl⟩ := bound hp
  obtain ⟨j, hj, rfl⟩ := bound hq
  unfold Safe
  rw [(labels h hi).1, (labels g hj).1, (labels h hi).2, (labels g hj).2]
  simp only [compatible, Bool.and_eq_true] at c
  exact ⟨Band.separate (r.x.contains hi) (u.x.contains hj) c.1.1.1,
    Band.separate (r.y.contains hi) (u.y.contains hj) c.1.1.2,
    Band.separate (r.s.contains hi) (u.s.contains hj) c.1.2.1,
    Band.separate (r.d.contains hi) (u.d.contains hj) c.1.2.2,
    Band.separate (r.s.contains hi) (u.d.contains hj) c.2.1,
    Band.separate (r.d.contains hi) (u.s.contains hj) c.2.2⟩

end Run
end Slater
