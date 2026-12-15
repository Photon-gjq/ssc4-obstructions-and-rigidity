import Std

/-!
Integral splitting of cyclic lifts. `IntModule` is Lean's built-in interface
for abelian groups with integer multiples. All lift laws are for positive
degrees. The quotient is presented by its fibers, so the statement works with
any concrete model Q of H/jA. No invariance of r under lifts is assumed.
-/
namespace SSC4
open Lean.Grind NatModule AddCommGroup AddCommMonoid

structure Hom (X Y : Type) [IntModule X] [IntModule Y] where
  app : X → Y
  add : ∀ x y, app (x + y) = app x + app y

variable {X Y : Type} [IntModule X] [IntModule Y]
instance : CoeFun (Hom X Y) (fun _ => X → Y) := ⟨Hom.app⟩

theorem Hom.zero (f : Hom X Y) : f 0 = 0 := by
  have h := f.add 0 0
  rw [add_zero] at h
  grind

theorem Hom.sub (f : Hom X Y) (x y : X) : f (x - y) = f x - f y := by
  have h := f.add (x - y) y
  rw [sub_add_cancel] at h
  grind

theorem Hom.mul (f : Hom X Y) (n : Nat) (x : X) : f (n • x) = n • f x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, f.zero]
  | succ n ih => rw [add_one_nsmul, f.add, ih, add_one_nsmul]

structure System (A H U Q : Type) [IntModule A] [IntModule H]
    [IntModule U] [IntModule Q] where
  j : Hom A H
  inj : Function.Injective j
  p : Hom H U
  q : Hom H Q
  onto : Function.Surjective q
  fiber : ∀ x y, q x = q y ↔ ∃ a, x = y + j a
  r : Hom U Q
  sectionLaw : ∀ x u, q x = r u → p x = u
  pj : ∀ a, p (j a) = 0
  L : Nat → Hom H H
  comp : ∀ m n, 0 < m → 0 < n → ∀ x, L m (L n x) = L (m*n) x
  scale : ∀ n, 0 < n → ∀ a, L n (j a) = n • j a
  preserve : ∀ n, 0 < n → ∀ x, p (L n x) = p x
  localize : ∀ x, ∃ N : Nat, 0 < N ∧ ∀ n, N ≤ n → q (L n x) = r (p x)

namespace System
variable {A H U Q : Type} [IntModule A] [IntModule H] [IntModule U] [IntModule Q]
variable (S : System A H U Q)

theorem commute (m n : Nat) (hm : 0 < m) (hn : 0 < n) (x : H) :
    S.L m (S.L n x) = S.L n (S.L m x) := by
  rw [S.comp m n hm hn, S.comp n m hn hm, Nat.mul_comm]

theorem stable {x : H} {u : U} (hx : S.q x = S.r u) (m : Nat) (hm : 0 < m) :
    S.q (S.L m x) = S.r u := by
  obtain ⟨N, hN, h⟩ := S.localize x
  rw [S.sectionLaw x u hx] at h
  obtain ⟨a, ha⟩ := (S.fiber (S.L N x) x).mp ((h N (Nat.le_refl N)).trans hx.symm)
  apply Eq.trans _ (h (m*N) (Nat.le_mul_of_pos_left N hm))
  rw [← S.comp m N hm hN, ha, Hom.add, S.scale m hm, ← S.j.mul]
  exact ((S.fiber _ _).mpr ⟨m • a, rfl⟩).symm

noncomputable def rep (u : U) : H := Classical.choose (S.onto (S.r u))

theorem rep_spec (u : U) : S.q (S.rep u) = S.r u :=
  Classical.choose_spec (S.onto (S.r u))

noncomputable def s (u : U) : H :=
  S.rep u + S.rep u - S.L 2 (S.rep u)

theorem lift_formula {x : H} {u : U} (hx : S.q x = S.r u) :
    S.s u = x + x - S.L 2 x := by
  obtain ⟨a, ha⟩ := (S.fiber x (S.rep u)).mp (hx.trans (S.rep_spec u).symm)
  unfold s
  rw [ha, Hom.add, S.scale 2 (by decide), add_one_nsmul, one_nsmul]
  grind

theorem lift_add (u v : U) : S.s (u + v) = S.s u + S.s v := by
  have h : S.q (S.rep u + S.rep v) = S.r (u + v) := by
    rw [Hom.add, S.rep_spec, S.rep_spec, Hom.add]
  rw [S.lift_formula h, Hom.add]
  unfold s
  grind

theorem lift_quotient (u : U) : S.q (S.s u) = S.r u := by
  unfold s
  rw [Hom.sub, Hom.add, S.stable (S.rep_spec u) 2 (by decide), S.rep_spec]
  grind

theorem right_inverse (u : U) : S.p (S.s u) = u :=
  S.sectionLaw _ _ (S.lift_quotient u)

theorem lift_fixed (m : Nat) (hm : 0 < m) (u : U) : S.L m (S.s u) = S.s u := by
  conv => rhs; rw [S.lift_formula (S.stable (S.rep_spec u) m hm)]
  unfold s
  rw [Hom.sub, Hom.add, S.commute m 2 hm (by decide)]

theorem lift_unique {x : H} {u : U} (hx : S.q x = S.r u) (hf : S.L 2 x = x) :
    x = S.s u := by rw [S.lift_formula hx, hf, add_sub_cancel]

/-- An actual sequence of local coefficients is unnecessary. -/
def Tail (x : H) (a : A) : Prop :=
  ∃ N : Nat, 0 < N ∧ ∀ n, N ≤ n → S.L n x = S.s (S.p x) + n • S.j a

theorem consecutive {x : H} {M : Nat} (hM : 0 < M) {a b : A}
    (ha : S.L M x = S.s (S.p x) + S.j a)
    (hb : S.L (M+1) x = S.s (S.p x) + S.j b)
    {n : Nat} (hn : 0 < n) (hc : S.q (S.L n x) = S.r (S.p x)) :
    S.L n x = S.s (S.p x) + n • S.j (b - a) := by
  obtain ⟨c, he⟩ := (S.fiber _ _).mp (hc.trans (S.lift_quotient (S.p x)).symm)
  have aux : ∀ k, 0 < k → ∀ z, S.L k x = S.s (S.p x) + S.j z →
      k • S.j c = n • S.j z := by
    intro k hk z hz
    have t := S.commute k n hk hn x
    rw [he, hz, Hom.add, Hom.add, S.lift_fixed k hk, S.lift_fixed n hn,
      S.scale k hk, S.scale n hn] at t
    exact (add_right_inj _ _ _).mp t
  have t := aux (M+1) (by omega) b hb
  rw [add_one_nsmul, aux M hM a ha] at t
  rw [he, Hom.sub, ← IntModule.zsmul_natCast_eq_nsmul, IntModule.zsmul_sub,
    IntModule.zsmul_natCast_eq_nsmul, IntModule.zsmul_natCast_eq_nsmul]
  grind

theorem tail_exists (x : H) : ∃ a, S.Tail x a := by
  obtain ⟨M, hM, h⟩ := S.localize x
  have pick : ∀ n, M ≤ n → ∃ a, S.L n x = S.s (S.p x) + S.j a :=
    fun n hn => (S.fiber _ _).mp ((h n hn).trans (S.lift_quotient (S.p x)).symm)
  obtain ⟨a, ha⟩ := pick M (by omega)
  obtain ⟨b, hb⟩ := pick (M+1) (by omega)
  exact ⟨b - a, M, hM, fun n hn => S.consecutive hM ha hb (by omega) (h n hn)⟩

theorem tail_unique {x : H} {a b : A} (ha : S.Tail x a) (hb : S.Tail x b) : a = b := by
  obtain ⟨M, _, f⟩ := ha
  obtain ⟨N, _, g⟩ := hb
  have eq : ∀ n, M + N ≤ n → n • S.j a = n • S.j b :=
    fun n hn => (add_right_inj _ _ _).mp ((f n (by omega)).symm.trans (g n (by omega)))
  have e := eq (M+N+1) (by omega)
  rw [add_one_nsmul, add_one_nsmul, eq (M+N) (by omega)] at e
  exact S.inj ((add_right_inj _ _ _).mp e)

noncomputable def d (x : H) : A := Classical.choose (S.tail_exists x)

theorem eventual (x : H) : S.Tail x (S.d x) := Classical.choose_spec (S.tail_exists x)

theorem disk_add (x y : H) : S.d (x + y) = S.d x + S.d y := by
  obtain ⟨M, hM, f⟩ := S.eventual x
  obtain ⟨N, _, g⟩ := S.eventual y
  apply S.tail_unique (S.eventual _)
  refine ⟨M+N, by omega, fun n hn => ?_⟩
  rw [Hom.add, f n (by omega), g n (by omega), Hom.add, S.lift_add, Hom.add, nsmul_add]
  grind

theorem disk_lift (x : H) (m : Nat) (hm : 0 < m) : S.d (S.L m x) = m • S.d x := by
  obtain ⟨N, hN, f⟩ := S.eventual x
  apply S.tail_unique (S.eventual _)
  refine ⟨N, hN, fun n hn => ?_⟩
  rw [S.commute n m (by omega) hm, S.comp m n hm (by omega),
      f _ (Nat.le_trans hn (Nat.le_mul_of_pos_left n hm)), S.preserve m hm,
      Nat.mul_comm, mul_nsmul, Hom.mul]

def K (k : H) : Prop := ∃ N : Nat, 0 < N ∧ ∀ n, N ≤ n → S.L n k = 0

theorem residual (x : H) : S.K (x - (S.j (S.d x) + S.s (S.p x))) := by
  obtain ⟨N, hN, f⟩ := S.eventual x
  refine ⟨N, hN, fun n hn => ?_⟩
  rw [Hom.sub, f n hn, Hom.add, S.scale n (by omega), S.lift_fixed n (by omega)]
  grind

theorem direct_sum (x : H) :
    ∃ k, S.K k ∧ x = S.j (S.d x) + S.s (S.p x) + k ∧
      ∀ a u l, S.K l → x = S.j a + S.s u + l → a = S.d x ∧ u = S.p x ∧ l = k := by
  refine ⟨_, S.residual x, by grind, ?_⟩
  intro a u l hl hx
  obtain ⟨N, hN, f⟩ := hl
  have pl : S.p l = 0 := by rw [← S.preserve N hN l, f N (by omega), Hom.zero]
  have pu : S.p x = u := by rw [hx, Hom.add, Hom.add, S.pj, S.right_inverse, pl]; grind
  have da : S.d x = a := by
    apply S.tail_unique (S.eventual _)
    refine ⟨N, hN, fun n hn => ?_⟩
    rw [pu, hx, Hom.add, Hom.add, f n hn, S.scale n (by omega), S.lift_fixed n (by omega)]
    grind
  rw [da, pu]
  grind

theorem kernel_sub {x y : H} (hx : S.K x) (hy : S.K y) : S.K (x-y) := by
  obtain ⟨M, _, f⟩ := hx
  obtain ⟨N, _, g⟩ := hy
  refine ⟨M+N, by omega, fun n hn => ?_⟩
  rw [Hom.sub, f n (by omega), g n (by omega), sub_self]

theorem kernel_zero : S.K 0 := ⟨1, by decide, fun n _ => (S.L n).zero⟩

theorem projections (a : A) (u : U) {k : H} (hk : S.K k) :
    S.d (S.j a + S.s u + k) = a ∧ S.p (S.j a + S.s u + k) = u := by
  obtain ⟨_, _, _, uniq⟩ := S.direct_sum (S.j a + S.s u + k)
  obtain ⟨ha, hu, _⟩ := uniq a u k hk rfl
  exact ⟨ha.symm, hu.symm⟩

theorem fixed_iff (x : H) : S.L 2 x = x ↔ ∃ u, x = S.s u := by
  constructor
  · intro hx
    obtain ⟨N, hN, h⟩ := S.localize x
    have powers : ∀ k : Nat, S.L (2^(k+1)) x = x := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih =>
        rw [Nat.pow_succ, ← S.comp _ 2 (Nat.pow_pos (by decide)) (by decide), hx, ih]
    have t := h (2^(N+1)) (by have := Nat.lt_two_pow_self (n := N+1); omega)
    rw [powers] at t
    exact ⟨S.p x, S.lift_unique t hx⟩
  · rintro ⟨u, rfl⟩
    exact S.lift_fixed 2 (by decide) u

theorem all_fixed_iff (x : H) : (∀ m, 0 < m → S.L m x = x) ↔ ∃ u, x = S.s u := by
  constructor
  · exact fun h => (S.fixed_iff x).mp (h 2 (by decide))
  · rintro ⟨u, rfl⟩ m hm
    exact S.lift_fixed m hm u

theorem trivial_iff_injective :
    (∀ u : U, u = 0) ↔ Function.Injective (fun x => S.L 2 x - x) := by
  constructor
  · intro h x y e
    have t : S.L 2 (x-y) = x-y := by rw [Hom.sub]; dsimp at e; grind
    obtain ⟨u, hu⟩ := (S.fixed_iff _).mp t
    have hz := S.lift_add 0 0
    rw [add_zero] at hz
    rw [h u] at hu
    grind
  · intro h u
    have e : S.s u = 0 := by
      apply h
      dsimp
      rw [S.lift_fixed 2 (by decide), Hom.zero, sub_self, sub_self]
    rw [← S.right_inverse u, e, Hom.zero]

end System
end SSC4
