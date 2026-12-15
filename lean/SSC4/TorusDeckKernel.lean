import SSC4.CyclicLiftSplitting

/-!
The geometric input is the marked-lattice displacement criterion of Note 24.
The freedom to change a lift contributes dL. It is gcd(d,m), not m, that
must divide the transverse multiplicity. Zero order means infinite order.
-/
namespace SSC4.Deck
open Lean.Grind NatModule

variable {G : Type} [IntModule G]

/-- A presentation of the exact annihilator, not just an upper bound on order. -/
def Order (g : G) (t : Nat) : Prop := ∀ n : Nat, n • g = 0 ↔ t ∣ n

/-- After taking account of the lift ambiguity, test the transverse count. -/
def Kernel (d m t : Nat) : Prop := Nat.gcd d m ∣ d / t

theorem kernel_iff {g : G} {t d : Nat} (ord : Order g t) (index : t ∣ d) (m : Nat) :
    Kernel d m t ↔ (d / Nat.gcd d m) • g = 0 := by
  rw [Kernel, ord, Nat.dvd_div_iff_mul_dvd index,
      Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left d m), Nat.mul_comm]

/-- The lift condition before reducing to the quotient.  Lattice elements
are represented by vectors in the ambient group, with membership read by π.
Torsion freeness is needed only in the ambient lattice B. -/
theorem lattice_iff {B : Type} [IntModule B] (π : B → G)
    (mapMul : ∀ (n : Nat) x, π (n • x) = n • π x)
    (cancel : ∀ (n : Nat), 0 < n → ∀ x y : B, n • x = n • y → x = y)
    {d : Nat} (hd : 0 < d) (m : Nat) (v : B) :
    (∃ l, π l = 0 ∧ d • v = Nat.gcd d m • l) ↔
      (d / Nat.gcd d m) • π v = 0 := by
  have eq : d • v = Nat.gcd d m • ((d / Nat.gcd d m) • v) := by
    rw [← mul_nsmul, Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)]
  rw [← mapMul]
  constructor
  · rintro ⟨l, hl, e⟩
    rw [cancel _ (Nat.gcd_pos_of_pos_left m hd) _ l (eq.symm.trans e), hl]
  · exact fun h => ⟨_, h, eq⟩

theorem cyclic_index {m : Nat} (hm : 0 < m) (g : G) :
    (m / Nat.gcd m m) • g = 0 ↔ g = 0 := by
  rw [Nat.gcd_self, Nat.div_self hm, one_nsmul]

theorem fourth_power {m : Nat} (hm : 0 < m) (g : G) (exponent : m • g = 0) :
    (m^4 / Nat.gcd (m^4) m) • g = 0 := by
  have e : m^4 = (m^2 * m) * m := by rw [Nat.pow_succ, Nat.pow_succ m 2]
  rw [e, Nat.gcd_eq_right (Nat.dvd_mul_left _ _), Nat.mul_div_cancel _ hm,
      mul_nsmul, exponent, nsmul_zero]

theorem infinite {d : Nat} (hd : 0 < d) (g : G) :
    (d / Nat.gcd d 0) • g = 0 ↔ g = 0 := by
  rw [Nat.gcd_zero_right, Nat.div_self hd, one_nsmul]

variable {B : Type} [IntModule B]

/-- Euclid's algorithm with subtraction inside any subgroup. -/
private theorem gcd_closed (P : B → Prop) (sub : ∀ x y, P x → P y → P (x-y))
    (mul : ∀ (n : Nat) x, P x → P (n • x)) (l : B) (d m : Nat)
    (hd : P (d • l)) (hm : P (m • l)) : P (Nat.gcd d m • l) := by
  induction d, m using Nat.gcd.induction with
  | H0 m => simpa using hm
  | H1 d m _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hd
    have e := sub _ _ hm (mul (m/d) _ hd)
    rw [← mul_nsmul, Nat.mul_comm, AddCommGroup.sub_eq_iff.mpr
      (show m • l = (m%d) • l + (d*(m/d)) • l by
        rw [← add_nsmul, Nat.mod_add_div])] at e
    exact e

/-- Start with an actual lift, not a divisibility test. Its displacement
can be changed by d times a lattice vector. The same lift works in all
coordinates. No finiteness or torsion-free hypothesis on G is needed. -/
theorem displacement_iff (π : Hom B G)
    (cancel : ∀ (n : Nat), 0 < n → ∀ x y : B, n • x = n • y → x = y)
    {d : Nat} (hd : 0 < d) (m : Nat) (v : B) :
    (∃ w l, π w = π v ∧ π l = 0 ∧ d • w = m • l) ↔
      (d / Nat.gcd d m) • π v = 0 := by
  constructor
  · rintro ⟨w,l,hw,hl,e⟩
    rw [← hw]
    apply (lattice_iff π π.mul cancel hd m w).mp
    obtain ⟨k,hk⟩ := Nat.gcd_dvd_right d m
    refine ⟨k • l, by rw [π.mul, hl, nsmul_zero], ?_⟩
    rw [e, ← mul_nsmul, ← hk]
  · intro h
    obtain ⟨l,hl,e⟩ := (lattice_iff π π.mul cancel hd m v).mpr h
    let P := fun x : B => ∃ a b, π a = 0 ∧ π b = 0 ∧ x = d • a + m • b
    have sub : ∀ x y, P x → P y → P (x-y) := by
      rintro x y ⟨a,b,ha,hb,rfl⟩ ⟨c,f,hc,hf,rfl⟩
      refine ⟨a-c,b-f,by rw [π.sub, ha, hc, AddCommGroup.sub_self],
        by rw [π.sub, hb, hf, AddCommGroup.sub_self], ?_⟩
      simp only [← IntModule.zsmul_natCast_eq_nsmul, IntModule.zsmul_sub]
      grind
    have mul : ∀ (n : Nat) x, P x → P (n • x) := by
      rintro n x ⟨a,b,ha,hb,rfl⟩
      refine ⟨n • a,n • b,by rw [π.mul, ha, nsmul_zero], by rw [π.mul, hb, nsmul_zero], ?_⟩
      rw [nsmul_add, ← mul_nsmul, ← mul_nsmul, ← mul_nsmul, ← mul_nsmul,
        Nat.mul_comm n d, Nat.mul_comm n m]
    have pd : P (d • l) := ⟨l,0,hl,π.zero,by rw [nsmul_zero, AddCommMonoid.add_zero]⟩
    have pm : P (m • l) := ⟨0,l,π.zero,hl,by rw [nsmul_zero, AddCommMonoid.zero_add]⟩
    obtain ⟨a,b,ha,hb,t⟩ := gcd_closed P sub mul l d m pd pm
    refine ⟨v-a,b,by rw [π.sub, ha]; grind,hb,?_⟩
    rw [← IntModule.zsmul_natCast_eq_nsmul, IntModule.zsmul_sub,
      IntModule.zsmul_natCast_eq_nsmul, IntModule.zsmul_natCast_eq_nsmul, e, t]
    grind

end SSC4.Deck
