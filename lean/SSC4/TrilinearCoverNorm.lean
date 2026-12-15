import SSC4.CyclicLiftSplitting

/-! Pullbacks of skew tables, including their diagonal terms (Note 94).
The binary norm proof below uses a halfway involution (Note 95). -/
namespace SSC4
open Lean.Grind NatModule

structure Skew (X U : Type) [IntModule X] [IntModule U] where
  val : X → X → X → U
  first : ∀ x x' y z, val (x+x') y z = val x y z + val x' y z
  second : ∀ x y y' z, val x (y+y') z = val x y z + val x y' z
  third : ∀ x y z z', val x y (z+z') = val x y z + val x y z'
  swap : ∀ x y z, val x y z = -val y x z
  last : ∀ x y z, val x y z = -val x z y

namespace Skew
variable {X Y Z U : Type} [IntModule X] [IntModule Y] [IntModule Z] [IntModule U]
variable (R : Skew X U)

def diag (x z : X) := R.val x x z

theorem diagonal_two (x z : X) : R.diag x z + R.diag x z = 0 := by
  unfold diag
  have := R.swap x x z
  grind

theorem diagonal_add (x y z : X) : R.diag (x+y) z = R.diag x z + R.diag y z := by
  unfold diag
  rw [R.first, R.second, R.second]
  have := R.swap x y z
  grind

theorem diagonal_last (x y z : X) : R.diag x (y+z) = R.diag x y + R.diag x z :=
  R.third x x y z

theorem diagonal_mod_two (x z a b : X) :
    R.diag (x + (a+a)) (z + (b+b)) = R.diag x z := by
  rw [R.diagonal_add, R.diagonal_add a, R.diagonal_two, R.diagonal_last,
      R.diagonal_last x b, R.diagonal_two]
  grind

def pull (i : Hom Y X) : Skew Y U where
  val x y z := R.val (i x) (i y) (i z)
  first := by intros; rw [Hom.add, R.first]
  second := by intros; rw [Hom.add, R.second]
  third := by intros; rw [Hom.add, R.third]
  swap := by intros; apply R.swap
  last := by intros; apply R.last

theorem cover_comp (i : Hom Y X) (j : Hom Z Y) :
    (R.pull i).pull j = R.pull ⟨fun x => i (j x), by intros; rw [Hom.add, Hom.add]⟩ := rfl

theorem cover_diagonal (i : Hom Y X) (x y : Y) :
    (R.pull i).diag x y = R.diag (i x) (i y) := rfl

theorem cover_scaling (i : Hom Y X) (a b c : Y) (x y z : X) (l m n : Nat)
    (ha : i a = l • x) (hb : i b = m • y) (hc : i c = n • z) :
    (R.pull i).val a b c = (l*m*n) • R.val x y z := by
  have f : ∀ t u v, R.val (l • t) u v = l • R.val t u v :=
    fun t u v => Hom.mul (⟨fun w => R.val w u v, fun a b => R.first a b u v⟩ : Hom X U) l t
  have g : ∀ t u v, R.val t (m • u) v = m • R.val t u v :=
    fun t u v => Hom.mul (⟨fun w => R.val t w v, fun a b => R.second t a b v⟩ : Hom X U) m u
  have h : R.val x y (n • z) = n • R.val x y z :=
    Hom.mul (⟨R.val x y, R.third x y⟩ : Hom X U) n z
  change R.val (i a) (i b) (i c) = _
  rw [ha, hb, hc, f, g, h, mul_nsmul, mul_nsmul]

/-- The two sheared values recover the fully repeated entry without division. -/
theorem equal_period (i : Hom Y X) (a b : Y) (x : X) (n : Nat)
    (ha : i a = n • x) :
    (R.pull i).diag a (a+b) - (R.pull i).diag a b = (n*n*n) • R.diag x x := by
  rw [diagonal_last, AddCommGroup.add_sub_cancel]
  exact R.cover_scaling i a a a x x x n n n ha ha ha

/-- Agreement on distinct generators and the two shear measurements
for each repeated pair suffices. No scalar is cancelled in the target.
The generating condition is the subgroup induction principle. -/
theorem cover_restriction (i : Hom Y X) (S : Skew Y U) (gen : Y → Prop)
    (span : ∀ P : Y → Prop, (∀ a, gen a → P a) → P 0 →
      (∀ a b, P a → P b → P (a-b)) → ∀ a, P a)
    (distinct : ∀ a b c, gen a → gen b → gen c → a ≠ b → a ≠ c → b ≠ c →
      S.val a b c = R.val (i a) (i b) (i c))
    (shear : ∀ a b, gen a → gen b → ∃ t,
      S.diag a (b+t) = R.diag (i a) (i (b+t)) ∧ S.diag a t = R.diag (i a) (i t)) :
    ∀ a b c, S.val a b c = (R.pull i).val a b c := by
  let T := R.pull i
  have diagEq : ∀ a b, gen a → gen b → S.val a a b = T.val a a b := by
    intro a b ha hb
    obtain ⟨t, e, f⟩ := shear a b ha hb
    change S.diag a (b+t) = T.diag a (b+t) at e
    change S.diag a t = T.diag a t at f
    rw [diagonal_last, diagonal_last, f] at e
    change S.diag a b = T.diag a b
    grind
  have onGen : ∀ a b c, gen a → gen b → gen c → S.val a b c = T.val a b c := by
    intro a b c ha hb hc
    by_cases ab : a = b
    · subst b
      exact diagEq a c ha hc
    by_cases ac : a = c
    · subst c
      rw [S.last, T.last, diagEq a b ha hb]
    by_cases bc : b = c
    · subst c
      rw [S.swap, T.swap, S.last b a b, T.last b a b, diagEq b a hb ha]
    exact distinct a b c ha hb hc ab ac bc
  have extend (f g : Hom Y U) (h : ∀ x, gen x → f x = g x) : ∀ x, f x = g x := by
    apply span _ h (by rw [Hom.zero, Hom.zero])
    intro a b ea eb
    rw [Hom.sub, Hom.sub, ea, eb]
  intro a b c
  refine extend ⟨fun t => S.val t b c, fun u v => S.first u v b c⟩
    ⟨fun t => T.val t b c, fun u v => T.first u v b c⟩ ?_ a
  intro x hx
  refine extend ⟨fun t => S.val x t c, fun u v => S.second x u v c⟩
    ⟨fun t => T.val x t c, fun u v => T.second x u v c⟩ ?_ b
  intro y hy
  exact extend ⟨S.val x y, S.third x y⟩ ⟨T.val x y, T.third x y⟩
    (fun z hz => onGen x y z hx hy hz) c

end Skew
end SSC4

namespace SSC4.Binary

abbrev V := Bool × Bool × Bool

def e₁ : V := (true, false, false)
def e₂ : V := (false, true, false)
def e₃ : V := (false, false, true)
def origin : V := (false, false, false)
def plus (x y : V) : V := (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2 ^^ y.2.2)
def linear (M : V → V) : Prop := ∀ x y, M (plus x y) = plus (M x) (M y)

def det (x y z : V) : Bool :=
  (x.1 && ((y.2.1 && z.2.2) ^^ (y.2.2 && z.2.1))) ^^
  (x.2.1 && ((y.2.2 && z.1) ^^ (y.1 && z.2.2))) ^^
  (x.2.2 && ((y.1 && z.2.1) ^^ (y.2.1 && z.1)))

private def mat (a b c x : V) : V :=
  plus (if x.1 then a else origin)
    (plus (if x.2.1 then b else origin) (if x.2.2 then c else origin))

-- An involution fixes a basis as an unordered set. In a Jordan basis,
-- replace a length-two block by a swapped pair. We check the equivalent
-- finite statement on the three columns, not on the tensor space.
private def pairTest (J : V → V) : Bool :=
  [e₁,e₂,e₃].any fun x =>
    [e₁,e₂,e₃,plus e₁ e₂,plus e₁ e₃,plus e₂ e₃,plus e₁ (plus e₂ e₃)].any fun z =>
      J z == z && det x (J x) z

private def test (a b c : V) : Bool :=
  let J := mat a b c
  !(J a == e₁ && J b == e₂ && J c == e₃) ||
    (a == e₁ && b == e₂ && c == e₃) || pairTest J

set_option maxHeartbeats 3000000 in
private theorem checked : ∀ a b c : V, test a b c = true := by
  have t : ∀ a b c d e f g i j : Bool, test (a,b,c) (d,e,f) (g,i,j) = true := by
    decide +kernel
  exact fun a b c => t a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2

private theorem col {J : V → V} (h : linear J) :
    mat (J e₁) (J e₂) (J e₃) = J := by
  have o : J origin = origin := by
    have p := h origin origin
    change J origin = plus (J origin) (J origin) at p
    simpa [plus, origin] using p
  funext x
  unfold mat
  unfold linear at h
  rw [← o, ← apply_ite J, ← apply_ite J, ← apply_ite J, ← h, ← h]
  exact congrArg J (by rcases x with ⟨_ | _, _ | _, _ | _⟩ <;> rfl)

private theorem involution {J : V → V} (h : linear J) (sq : ∀ x, J (J x) = x) :
    J = id ∨ ∃ x z, J z = z ∧ det x (J x) z = true := by
  have k := checked (J e₁) (J e₂) (J e₃)
  simp only [test, col h, sq, beq_self_eq_true, Bool.and_true, Bool.not_true,
    Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  rcases k with ⟨⟨a,b⟩,c⟩ | k
  · left
    rw [← col h, a, b, c]
    exact col (J := id) (by intro x y; rfl)
  · right
    simp only [pairTest, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨x, _, z, _, p⟩ := k
    exact ⟨x,z,p⟩

def power (M : V → V) : Nat → V → V
  | 0 => id
  | n+1 => fun x => M (power M n x)

private theorem power_add (M : V → V) (n k : Nat) (x : V) :
    power M (n+k) x = power M k (power M n x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg M ih

private theorem power_linear {M : V → V} (h : linear M) (n : Nat) :
    linear (power M n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro x y
    simp only [power, ih x y, h (power M n x) (power M n y)]

abbrev Table := V → V → V → Bool

def norm (M : V → V) (f : Table) : Nat → Table
  | 0 => fun _ _ _ => false
  | n+1 => fun x y z => norm M f n x y z ^^ f (power M n x) (power M n y) (power M n z)

private theorem norm_add (M : V → V) (f : Table) (n k : Nat) (x y z : V) :
    norm M f (n+k) x y z = (norm M f n x y z ^^
      norm M f k (power M n x) (power M n y) (power M n z)) := by
  induction k with
  | zero => simp [norm]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [norm, ih, Bool.xor_assoc, power_add]

/-- Stronger than the symmetric trilinear case. Only the first swap is used.
The closure condition M^(2k)=1 is essential to this orbit argument. -/
theorem even_norm_ne_det (M : V → V) (h : linear M) (k : Nat)
    (closed : ∀ x, power M (k+k) x = x) (f : Table)
    (swap : ∀ x y z, f x y z = f y x z) :
    norm M f (k+k) ≠ det := by
  have symm : ∀ n x y z, norm M f n x y z = norm M f n y x z := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro x y z
      simp only [norm, ih x y z, swap (power M n x) (power M n y)]
  have sq : ∀ x, power M k (power M k x) = x := fun x =>
    (power_add M k k x).symm.trans (closed x)
  intro eq
  rcases involution (power_linear h k) sq with r | ⟨x,z,hz,hd⟩
  · have t : norm M f (k+k) e₁ e₂ e₃ = true := by rw [eq]; rfl
    rw [norm_add, r] at t
    simp at t
  · rw [← eq, norm_add, sq, hz, symm k x (power M k x), Bool.xor_self] at hd
    contradiction

end SSC4.Binary
