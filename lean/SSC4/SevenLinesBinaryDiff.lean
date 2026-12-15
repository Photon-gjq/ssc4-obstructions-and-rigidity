import SSC4.TrilinearCoverNorm

/-!
Note 113 has signed differences in an arbitrary abelian group. Note 115
has an unsigned sum on integral cycles of exponent two. Keep these separate.
-/
namespace SSC4.Seven
open Lean.Grind Binary
variable {U : Type} [IntModule U]

/-- Six coefficients in the Boolean monomials x,y,z,xy,xz,yz.
The diagonal of a generator-change matrix uses x²=x. -/
structure Quad (U : Type) where
  a : U
  b : U
  c : U
  ab : U
  ac : U
  bc : U

def bit (x : Bool) (u : U) : U := if x then u else 0

def read (q : Quad U) (w : V) : U :=
  let (x,y,z) := w
  bit x q.a + bit y q.b + bit z q.c +
  bit (x && y) q.ab + bit (x && z) q.ac + bit (y && z) q.bc

/-- The ratio of two cyclic charts descends to a half-period quotient.
Here v = 2x in that quotient, so the skew error vanishes even with torsion. -/
theorem chart_ratio {X : Type} [IntModule X] (R : Skew X U) (x v y : X)
    (hv : v = x+x) : R.val x v y = 0 := by
  rw [hv, R.second]
  exact R.diagonal_two x y

/-- Three generator changes, each evaluated on all three coordinates. -/
def liftChange (a b c : V → U) (w : V) : U :=
  let (x,y,z) := w
  let row := fun f : V → U => bit x (f e₁) + bit y (f e₂) + bit z (f e₃)
  bit x (row a) + bit y (row b) + bit z (row c)

theorem lift_quadratic (a b c : V → U) (w : V) :
    liftChange a b c w = read ⟨a e₁, b e₂, c e₃, a e₂ + b e₁,
      a e₃ + c e₁, b e₃ + c e₂⟩ w := by
  rcases w with ⟨_ | _, _ | _, _ | _⟩ <;> simp [liftChange, read, bit] <;> grind

def cube (u : U) (w : V) : U := bit (w.1 && w.2.1 && w.2.2) u

def diff (r : V → U) :=
  r e₁ + r e₂ + r e₃ - r (plus e₁ e₂) - r (plus e₁ e₃) - r (plus e₂ e₃) +
    r (plus e₁ (plus e₂ e₃))

def total (r : V → U) :=
  r e₁ + r e₂ + r e₃ + r (plus e₁ e₂) + r (plus e₁ e₃) + r (plus e₂ e₃) +
    r (plus e₁ (plus e₂ e₃))

theorem third_difference (q : Quad U) (u : U) :
    diff (fun w => read q w + cube u w) = u := by
  simp [diff, read, cube, bit, plus, e₁, e₂, e₃]
  grind

/-- Chart changes are alternating corrections evaluated twice on the
same vector. Each of the seven lines may use its own correction. -/
def chart (c : V → Quad U) (w : V) : U :=
  let (x,y,z) := w
  let q := c w
  (bit (x && y) q.ab - bit (y && x) q.ab) +
  (bit (x && z) q.ac - bit (z && x) q.ac) +
  (bit (y && z) q.bc - bit (z && y) q.bc)

theorem chart_zero (c : V → Quad U) (w : V) : chart c w = 0 := by
  rcases w with ⟨x,y,z⟩
  unfold chart
  dsimp
  rw [Bool.and_comm x y, Bool.and_comm x z, Bool.and_comm y z]
  grind

/-- Evaluate the three pair terms L12, L13, L23 of Note 113 on
the remaining coordinate. The signs agree in U[2]. -/
def pairs (u : U) (w : V) : U :=
  let (x,y,z) := w
  bit (x && y) (bit z u) + bit (x && z) (bit y u) + bit (y && z) (bit x u)

theorem cubic (u : U) (hu : u + u = 0) (w : V) : pairs u w = cube u w := by
  rcases w with ⟨_ | _, _ | _, _ | _⟩ <;> simp [pairs, cube, bit] <;> grind

theorem seven_lines (u : U) (hu : u + u = 0) (base lifts : Quad U)
    (charts : V → Quad U) :
    diff (fun w => read base w + read lifts w + pairs u w + chart charts w) = u := by
  simp only [chart_zero, cubic u hu, AddCommMonoid.add_zero]
  simp [diff, read, cube, bit, plus, e₁, e₂, e₃]
  grind

/-- Quadratic homology coordinates pair evenly with the seven lines.
The triple pairs once. The six coefficients are images of C₂ generators. -/
def Two (q : Quad U) : Prop :=
  q.a + q.a = 0 ∧ q.b + q.b = 0 ∧ q.c + q.c = 0 ∧
  q.ab + q.ab = 0 ∧ q.ac + q.ac = 0 ∧ q.bc + q.bc = 0

theorem cycle_sum (q : Quad U) (t : U) (h : Two q) :
    total (fun w => read q w + cube t w) = t := by
  simp [total, read, cube, bit, plus, e₁, e₂, e₃]
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := h
  grind

theorem every_lift {Lift : Type} (r : Lift → V → U) (t : U) (ht : t ≠ 0)
    (htot : ∀ l, total (r l) = t) : ∀ l, ∃ w, w ≠ origin ∧ r l w ≠ 0 := by
  intro l
  apply Classical.byContradiction
  intro h
  have z (w : V) (hw : w ≠ origin) : r l w = 0 := by
    apply Classical.byContradiction
    intro e
    exact h ⟨w, hw, e⟩
  apply ht
  rw [← htot l]
  unfold total
  rw [z e₁ (by decide), z e₂ (by decide), z e₃ (by decide),
      z (plus e₁ e₂) (by decide), z (plus e₁ e₃) (by decide),
      z (plus e₂ e₃) (by decide), z (plus e₁ (plus e₂ e₃)) (by decide)]
  grind

end SSC4.Seven
