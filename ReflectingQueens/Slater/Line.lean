module

@[expose] public section

/-!
# Separation of finite arithmetic progressions

The index k is unbounded. The endpoints vary affinely with k. An oriented
line starts at one end of such a progression and is traversed in unit
increments of its index j. Step zero is allowed for a single point.
-/
namespace Slater

structure Band where
  lo : Nat
  inc : Nat
  hi : Nat
  grow : Nat
  step : Nat

namespace Band

def Has (b : Band) (k z : Nat) : Prop :=
  b.lo + b.inc*k ≤ z ∧ z ≤ b.hi + b.grow*k ∧
    ∃ j, z = b.lo + b.inc*k + b.step*j

def below (b c : Band) : Bool := decide (b.hi < c.lo) && decide (b.grow ≤ c.inc)

def modular (h : Nat) (b c : Band) : Bool :=
  b.step % h == 0 && c.step % h == 0 && b.inc % h == c.inc % h &&
    b.lo % h != c.lo % h

def apart (h : Nat) (b c : Band) : Bool :=
  b.below c || c.below b || modular h b c

theorem strict {b c : Band} {k x y : Nat} (hx : b.Has k x) (hy : c.Has k y)
    (test : b.below c) : x < y := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at test
  have le := Nat.mul_le_mul_right k test.2
  exact Nat.lt_of_le_of_lt hx.2.1 (Nat.lt_of_lt_of_le
    (Nat.add_lt_add_of_lt_of_le test.1 le) hy.1)

theorem separate {b c : Band} {k x y h : Nat} (hx : b.Has k x) (hy : c.Has k y)
    (test : apart h b c) : x ≠ y := by
  simp only [apart, Bool.or_eq_true] at test
  rcases test with (e | e) | e
  · exact Nat.ne_of_lt (strict hx hy e)
  · exact Nat.ne_of_gt (strict hy hx e)
  simp only [modular, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at e
  obtain ⟨⟨⟨hb, hc⟩, slope⟩, diff⟩ := e
  obtain ⟨i, rfl⟩ := hx.2.2
  obtain ⟨j, rfl⟩ := hy.2.2
  intro eq
  have shift : (b.inc*k + b.step*i) % h = (c.inc*k + c.step*j) % h := by
    rw [Nat.add_mod, Nat.add_mod (c.inc*k), Nat.mul_mod b.inc, Nat.mul_mod c.inc,
      Nat.mul_mod b.step, Nat.mul_mod c.step, slope, hb, hc, Nat.zero_mul, Nat.zero_mul]
  obtain ⟨u, v, hc⟩ := Nat.mod_eq_mod_iff.mp shift
  exact diff (Nat.mod_eq_mod_iff.mpr ⟨v, u, by omega⟩)

end Band

structure Line where
  low : Nat
  slope : Nat
  stride : Nat
  backward : Bool

namespace Line

def band (d : Line) (f t : Nat) : Band :=
  ⟨d.low, d.slope, d.low + d.stride*(f-1), d.slope + d.stride*t, d.stride⟩

def index (d : Line) (f t k j : Nat) :=
  if d.backward then (f-1 + t*k) - j else j

def val (d : Line) (f t k j : Nat) :=
  d.low + d.slope*k + d.stride*d.index f t k j

def up (d : Line) := if d.backward then 0 else d.stride
def down (d : Line) := if d.backward then d.stride else 0
def start (d : Line) (f : Nat) := d.low + d.down*(f-1)
def rate (d : Line) (t : Nat) := d.slope + d.down*t

theorem affine (d : Line) {f t k j : Nat} (hj : j ≤ f-1 + t*k) :
    d.val f t k j + d.down*j = d.start f + d.rate t*k + d.up*j := by
  cases h : d.backward
  · simp [val, index, down, up, start, rate, h]
  · simp only [val, index, down, up, start, rate, h, ite_true, Nat.zero_mul,
      Nat.add_zero, Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hj]
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega

theorem contains (d : Line) {f t k j : Nat} (hj : j ≤ f-1 + t*k) :
    (d.band f t).Has k (d.val f t k j) := by
  have le : d.index f t k j ≤ f-1 + t*k := by
    unfold index
    split
    · exact Nat.sub_le _ _
    · exact hj
  have bound := Nat.mul_le_mul_left d.stride le
  rw [Nat.mul_add, ← Nat.mul_assoc] at bound
  refine ⟨Nat.le_add_right _ _, ?_, d.index f t k j, rfl⟩
  simp only [band, val, Nat.add_mul]
  omega

theorem injective (d : Line) {f t k i j : Nat} (hi : i ≤ f-1 + t*k)
    (hj : j ≤ f-1 + t*k) (pos : 0 < d.stride ∨ (f = 1 ∧ t = 0))
    (eq : d.val f t k i = d.val f t k j) : i = j := by
  rcases pos with h | ⟨rfl, rfl⟩
  · have e := Nat.eq_of_mul_eq_mul_left h (Nat.add_left_cancel eq)
    unfold index at e
    split at e <;> omega
  · simp at hi hj
    omega

end Line
end Slater
