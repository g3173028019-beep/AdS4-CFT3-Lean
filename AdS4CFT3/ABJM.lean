import AdS4CFT3.PolynomialChain
import AdS4CFT3.Gravity
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-!
# The rank-one ABJM gauge quotient and its orbifold projections

Reference: Aharony–Bergman–Jafferis–Maldacena, arXiv:0806.1218v4, §2.3.
The inputs are the four complex scalars and the periodic dual-photon gauge law
of the Abelian model. The orbit-space correspondence is proved, not assumed.
This is a set-level equivalence, not an equivalence of SCFTs or of path integrals.
-/

namespace AdS4CFT3.ABJM
noncomputable section

abbrev C4 := Fin 4 → ℂ
abbrev ColorMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev UN (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

/-- The action on any of the four scalar matrices in the `(N,N̄)` representation. -/
def bifundamental {n : ℕ} (p : UN n × UN n) (Y : ColorMatrix n) : ColorMatrix n :=
  p.1.val * Y * star p.2.val

theorem bifundamental_comp {n : ℕ} (p q : UN n × UN n) (Y : ColorMatrix n) :
    bifundamental (p * q) Y = bifundamental p (bifundamental q Y) := by
  change (p.1.val * q.1.val) * Y * star (p.2.val * q.2.val) = _
  simp only [bifundamental, star_mul, mul_assoc]

theorem bifundamental_identity {n : ℕ} (Y : ColorMatrix n) :
    bifundamental (1 : UN n × UN n) Y = Y := by
  change (1 : ColorMatrix n) * Y * star 1 = Y
  simp

/-- Hermitian three-bracket used in the matrix presentation of ABJM; the third
    slot is antilinear. Overall normalization is omitted. -/
def threeBracket {R : Type*} [Ring R] [StarRing R] (X Y Z : R) : R :=
  X * star Z * Y - Y * star Z * X

theorem fundamental_identity {R : Type*} [Ring R] [StarRing R] (X Y Z U V : R) :
    threeBracket (threeBracket X Y Z) U V =
      threeBracket (threeBracket X U V) Y Z + threeBracket X (threeBracket Y U V) Z -
        threeBracket X Y (threeBracket Z V U) := by
  simp only [threeBracket, star_sub, star_mul, star_star]
  noncomm_ring

/-- Covariance of the hermitian matrix product after the two inner contractions. -/
theorem triple_product_covariant {n : ℕ} (p : UN n × UN n) (X Y Z : ColorMatrix n) :
    bifundamental p X * star (bifundamental p Z) * bifundamental p Y =
      bifundamental p (X * star Z * Y) := by
  simp only [bifundamental, star_mul, star_star]
  calc
    _ = p.1.val * X * (star p.2.val * p.2.val) * star Z * (star p.1.val * p.1.val) *
          Y * star p.2.val := by simp only [mul_assoc]
    _ = _ := by simp only [Matrix.UnitaryGroup.star_mul_self, mul_one, mul_assoc]

/-- The ABJM three-bracket transforms as bifundamental matter itself. -/
theorem bracket_covariant {n : ℕ} (p : UN n × UN n) (X Y Z : ColorMatrix n) :
    threeBracket (bifundamental p X) (bifundamental p Y) (bifundamental p Z) =
      bifundamental p (threeBracket X Y Z) := by
  simp only [threeBracket]
  rw [triple_product_covariant, triple_product_covariant]
  simp only [bifundamental, mul_sub, sub_mul]

/-- `Tr(Yᴵ(Yᴶ)†)` is a genuine U(N)×U(N)-invariant scalar composite. -/
theorem meson_invariant {n : ℕ} (p : UN n × UN n) (X Y : ColorMatrix n) :
    Matrix.trace (bifundamental p X * star (bifundamental p Y)) = Matrix.trace (X * star Y) := by
  simp only [bifundamental, star_mul, star_star]
  calc
    _ = Matrix.trace (p.1.val * X * (star p.2.val * p.2.val) * star Y * star p.1.val) := by
      simp only [mul_assoc]
    _ = Matrix.trace (p.1.val * (X * star Y) * star p.1.val) := by
      simp only [Matrix.UnitaryGroup.star_mul_self, mul_one, mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_cycle, Matrix.UnitaryGroup.star_mul_self, one_mul]

/-- Classical Abelian superpotential in its two trace-word expansion, with the
    irrelevant overall factor suppressed. At rank one the two words cancel. -/
theorem abelian_superpotential_zero (A₁ A₂ B₁ B₂ : ℂ) :
    A₁ * B₁ * A₂ * B₂ - A₁ * B₂ * A₂ * B₁ = 0 := by ring

/-- Opposite-level Abelian CS pairing in the baryonic/diagonal basis. This is
    the polarization identity for coefficients, not an identity of action integrals. -/
theorem opposite_level_mixed_pairing (k a b c d : ℝ) :
    2 * (k * a * c + (-k) * b * d) =
      k * ((a - b) * (c + d) + (a + b) * (c - d)) := by ring

/-- Vacuum matter together with the phase `e^(iτ)` of the compact dual photon. -/
@[ext] structure Extended (k : ℕ) where
  matter : C4
  photon : Circle

/-- `Y ↦ gY`, `τ ↦ τ-kθ` for `g = exp(iθ)`; rank-one gauge action. -/
instance (k : ℕ) : MulAction Circle (Extended k) where
  smul g p := ⟨g • p.matter, p.photon / g ^ k⟩
  one_smul := by
    rintro ⟨x, t⟩
    change Extended.mk ((1 : Circle) • x) (t / (1 : Circle) ^ k) = _
    simp
  mul_smul := by
    rintro g h ⟨x, t⟩
    change Extended.mk ((g * h) • x) (t / (g * h) ^ k) =
      Extended.mk (g • (h • x)) ((t / h ^ k) / g ^ k)
    simp only [mul_smul, mul_pow, div_eq_mul_inv, mul_inv_rev, mul_assoc]

/-- The actual subgroup of gauge phases that leave the unit photon slice fixed. -/
abbrev residual (k : ℕ) : Subgroup Circle := (powMonoidHom k : Circle →* Circle).ker

@[simp] theorem mem_residual_iff {k : ℕ} {g : Circle} : g ∈ residual k ↔ g ^ k = 1 := Iff.rfl

/-- Repackage Mathlib's unit-valued roots as the subgroup that appears in our gauge law. -/
def rootsResidualEquiv (k : ℕ) : rootsOfUnity k Circle ≃* residual k where
  toFun w := ⟨w.val.val, (mem_rootsOfUnity' _ _).mp w.property⟩
  invFun g := ⟨toUnits g.val, (mem_rootsOfUnity' _ _).mpr g.property⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Canonical isomorphism from `ℤ/kℤ`, with addition viewed multiplicatively, to
    the residual U(1) subgroup. This imports Mathlib's bijective circle character. -/
def cyclicResidualEquiv (k : ℕ) [NeZero k] : Multiplicative (ZMod k) ≃* residual k :=
  let e : Multiplicative (ZMod k) ≃* ↥(rootsOfUnity k Circle) :=
    MulEquiv.ofBijective (ZMod.rootsOfUnityAddChar k).toMonoidHom (by
      exact (bijective_rootsOfUnityAddChar k).comp Multiplicative.toAdd.bijective)
  e.trans (rootsResidualEquiv k)

def slice (k : ℕ) (x : C4) : Extended k := ⟨x, 1⟩

/-- Restricting full gauge equivalence to the gauge-fixed slice gives precisely
    the residual equivalence, including at the origin where the action is not free. -/
theorem slice_orbit_iff (k : ℕ) (x y : C4) :
    (MulAction.orbitRel Circle (Extended k)) (slice k x) (slice k y) ↔
      (MulAction.orbitRel (residual k) C4) x y := by
  change (∃ g : Circle, g • slice k y = slice k x) ↔ (∃ h : residual k, h • y = x)
  constructor
  · rintro ⟨g, h⟩
    have hp := congrArg Extended.photon h
    change (1 : Circle) / g ^ k = 1 at hp
    have hg : g ^ k = 1 := by simpa using hp
    exact ⟨⟨g, hg⟩, congrArg Extended.matter h⟩
  · rintro ⟨⟨g, hg⟩, h⟩
    refine ⟨g, ?_⟩
    apply Extended.ext
    · exact h
    · change (1 : Circle) / g ^ k = 1
      simp [mem_residual_iff.mp hg]

/-- The power map on the compact U(1) is onto for positive level. -/
theorem photon_root {k : ℕ} (hk : 0 < k) (t : Circle) : ∃ g : Circle, g ^ k = t := by
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, Circle.exp a = t := ⟨_, Circle.exp_arg t⟩
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  refine ⟨Circle.exp (a / k), ?_⟩
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  congr 1
  field_simp

/-- On the slice, the residual transformations are the rotations through integer
    multiples of `2π/k`, rather than a continuous U(1). -/
theorem residual_angles {k : ℕ} (hk : 0 < k) (θ : ℝ) :
    Circle.exp θ ∈ residual k ↔ ∃ n : ℤ, θ = n * (2 * Real.pi / k) := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  rw [mem_residual_iff, ← Circle.exp_nsmul, nsmul_eq_mul, Circle.exp_eq_one]
  constructor
  · rintro ⟨n, he⟩
    exact ⟨n, by field_simp; linarith⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by field_simp⟩

abbrev Orbifold (k : ℕ) := Quotient (MulAction.orbitRel (residual k) C4)
abbrev GaugeVacua (k : ℕ) := Quotient (MulAction.orbitRel Circle (Extended k))

/-- Canonical map from residual orbits to full gauge orbits, with no gauge choice. -/
def sliceMap (k : ℕ) : Orbifold k → GaugeVacua k :=
  Quotient.map (slice k) (fun x y h => (slice_orbit_iff k x y).2 h)

theorem sliceMap_bijective {k : ℕ} (hk : 0 < k) : Function.Bijective (sliceMap k) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    intro he
    exact Quotient.sound ((slice_orbit_iff k x y).1 (Quotient.exact he))
  · intro a
    induction a using Quotient.inductionOn with | _ p =>
    obtain ⟨g, hg⟩ := photon_root hk p.photon
    refine ⟨Quotient.mk _ (g • p.matter), Quotient.sound ?_⟩
    change ∃ h : Circle, h • p = slice k (g • p.matter)
    refine ⟨g, Extended.ext rfl ?_⟩
    change p.photon / g ^ k = 1
    simp [hg]

/-- The Abelian ABJM dual photon gauge quotient is `ℂ⁴/μₖ` as a set. -/
def rankOneModuliEquiv {k : ℕ} (hk : 0 < k) : GaugeVacua k ≃ Orbifold k :=
  (Equiv.ofBijective (sliceMap k) (sliceMap_bijective hk)).symm

/-- The scalar action is free off the origin, including on the unit link `S⁷`.
    Stated without choosing a norm so it applies to any point with a nonzero coordinate. -/
theorem scalar_action_free_off_origin (g : Circle) (x : C4)
    (hx : ∃ j, x j ≠ 0) (hf : g • x = x) : g = 1 := by
  obtain ⟨j, hj⟩ := hx
  have h := congrFun hf j
  change (g : ℂ) * x j = x j at h
  apply Circle.ext
  change (g : ℂ) = 1
  exact (mul_right_cancel₀ hj) (h.trans (one_mul (x j)).symm)

/-- The standard residual phase, specifically the image of `1 ∈ ℤ/k`. -/
def residualGenerator (k : ℕ) [NeZero k] : residual k :=
  cyclicResidualEquiv k (Multiplicative.ofAdd (1 : ZMod k))

theorem residualGenerator_pow_eq_one_iff (k d : ℕ) [NeZero k] :
    residualGenerator k ^ d = 1 ↔ k ∣ d := by
  rw [residualGenerator, ← map_pow, ← (cyclicResidualEquiv k).map_one,
      (cyclicResidualEquiv k).injective.eq_iff]
  change d • (1 : ZMod k) = 0 ↔ k ∣ d
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff]

/-- Orthogonality criterion for triviality of a Hopf character on the residual group. -/
theorem residual_character_trivial_iff (k d : ℕ) [NeZero k] :
    (∀ g : residual k, ((g : Circle) : ℂ) ^ d = 1) ↔ k ∣ d := by
  constructor
  · intro h
    apply (residualGenerator_pow_eq_one_iff k d).1
    apply Subtype.ext
    apply Circle.ext
    simpa using h (residualGenerator k)
  · rintro ⟨m, rfl⟩ g
    have hg : (g : Circle) ^ k = 1 := g.property
    have hc := congrArg (fun w : Circle => (w : ℂ)) hg
    simp only [Circle.coe_pow, Circle.coe_one] at hc
    rw [pow_mul, hc, one_pow]

abbrev Coordinates := MvPolynomial (Fin 4) ℂ

/-- Pullback on coordinate polynomials for the diagonal map `Y ↦ zY`. -/
def phasePull (z : ℂ) : Coordinates →ₐ[ℂ] Coordinates :=
  MvPolynomial.aeval (z • (MvPolynomial.X : Fin 4 → Coordinates))

/-- A monomial of total degree `d` transforms with Hopf charge `d`. -/
theorem coeff_phasePull (z : ℂ) (p : Coordinates) (e : Fin 4 →₀ ℕ) :
    (phasePull z p).coeff e = z ^ e.degree * p.coeff e := by
  induction p using MvPolynomial.induction_on' with
  | monomial f a =>
    have hm := (MvPolynomial.isHomogeneous_monomial (d := f) a rfl).aeval_smul z
      (MvPolynomial.X : Fin 4 → Coordinates)
    rw [phasePull, hm, MvPolynomial.aeval_X_left_apply, AddMonoidAlgebra.coeff_smul_apply]
    by_cases h : e = f
    · subst f; simp [smul_eq_mul]
    · simp [MvPolynomial.coeff_monomial, h]
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq, mul_add]

/-- Equality of all evaluations agrees with pullback on the coordinate ring. -/
theorem eval_phasePull (z : ℂ) (x : C4) (p : Coordinates) :
    MvPolynomial.eval x (phasePull z p) = MvPolynomial.eval (z • x) p := by
  change MvPolynomial.aeval x (MvPolynomial.aeval (z • MvPolynomial.X) p) =
    MvPolynomial.aeval (z • x) p
  rw [MvPolynomial.comp_aeval_apply]
  simp only [Pi.smul_apply, map_smul, MvPolynomial.aeval_X]
  rfl

/-- Which complex coordinate polynomials descend to functions on `ℂ⁴/μₖ`?
    Exactly those with every supported total degree a multiple of `k`. In particular
    there is no cancellation between monomials of forbidden degree. -/
theorem coordinate_selection_rule (k : ℕ) [NeZero k] (p : Coordinates) :
    (∀ (g : residual k) (x : C4), MvPolynomial.eval (g • x) p = MvPolynomial.eval x p) ↔
      ∀ e, p.coeff e ≠ 0 → k ∣ e.degree := by
  constructor
  · intro h e he
    apply (residual_character_trivial_iff k e.degree).1
    intro g
    have hg : phasePull ((g : Circle) : ℂ) p = p := by
      apply MvPolynomial.funext
      intro x
      rw [eval_phasePull]
      exact h g x
    have hv := congrArg (fun q : Coordinates => q.coeff e) hg
    change (phasePull ((g : Circle) : ℂ) p).coeff e = p.coeff e at hv
    rw [coeff_phasePull] at hv
    exact mul_right_cancel₀ he (hv.trans (one_mul _).symm)
  · intro h g x
    have hp : phasePull ((g : Circle) : ℂ) p = p := by
      apply MvPolynomial.ext
      intro e
      rw [coeff_phasePull]
      by_cases he : p.coeff e = 0
      · simp [he]
      · rw [(residual_character_trivial_iff k e.degree).2 (h e he) g, one_mul]
    change MvPolynomial.eval (((g : Circle) : ℂ) • x) p = _
    rw [← eval_phasePull, hp]

/-- A transverse chiral spinor weight is specified by its set of minus signs.
    Even parity selects one chirality. The Hopf U(1) charge is half the sum of
    the four signs, namely `2-|s|`. We use the standard lift of the orbifold generator. -/
def invariantSpinWeights (k : ℕ) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun s => Even s.card ∧ (k : ℤ) ∣ 2 - (s.card : ℤ)

theorem count_spin_weights_one : (invariantSpinWeights 1).card = 8 := by decide

theorem count_spin_weights_two : (invariantSpinWeights 2).card = 8 := by decide

theorem spin_weight_criterion {k : ℕ} (hk : 2 < k) (s : Finset (Fin 4)) :
    s ∈ invariantSpinWeights k ↔ s.card = 2 := by
  have hc : s.card ≤ 4 := by simpa using s.card_le_univ
  have hndn : ¬ k ∣ 2 := fun h => (not_le_of_gt hk) (Nat.le_of_dvd (by decide) h)
  have hnd : ¬ (k : ℤ) ∣ 2 := by exact_mod_cast hndn
  simp only [invariantSpinWeights, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨m, hm⟩, hd⟩
    have cases' : s.card = 0 ∨ s.card = 2 ∨ s.card = 4 := by omega
    rcases cases' with h | h | h
    · exact False.elim (hnd (by simpa [h] using hd))
    · exact h
    · have hn : (k : ℤ) ∣ -2 := by norm_num [h] at hd ⊢; exact hd
      exact False.elim (hnd (dvd_neg.mp hn))
  · rintro h
    simp [h]

theorem count_spin_weights_above_two {k : ℕ} (hk : 2 < k) :
    (invariantSpinWeights k).card = 6 := by
  have he : invariantSpinWeights k = Finset.univ.filter (fun s : Finset (Fin 4) => s.card = 2) := by
    ext s
    simp [spin_weight_criterion hk]
  rw [he]
  decide

/-- Twice the SU(4)-projected ABJM tensor in Bagger–Lambert eq. (52). -/
def bracketTrace {n : ℕ} (Y : Fin 4 → ColorMatrix n) (d : Fin 4) : ColorMatrix n :=
  ∑ e, threeBracket (Y e) (Y d) (Y e)

def twiceUpsilon {n : ℕ} (Y : Fin 4 → ColorMatrix n) (b c d : Fin 4) : ColorMatrix n :=
  2 • threeBracket (Y c) (Y d) (Y b) -
    (if b = c then bracketTrace Y d else 0) +
    (if b = d then bracketTrace Y c else 0)

theorem contracted_upsilon {n : ℕ} (Y : Fin 4 → ColorMatrix n) (d : Fin 4) :
    ∑ b, twiceUpsilon Y b b d = -(bracketTrace Y d) := by
  simp only [twiceUpsilon, ite_true, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq', Finset.mem_univ]
  change (2 : ℕ) • bracketTrace Y d - (4 : ℕ) • bracketTrace Y d + bracketTrace Y d = _
  abel

theorem upsilon_zero_iff_triples {n : ℕ} (Y : Fin 4 → ColorMatrix n) :
    (∀ b c d, twiceUpsilon Y b c d = 0) ↔
      ∀ c d b, threeBracket (Y c) (Y d) (Y b) = 0 := by
  constructor
  · intro h c d b
    have htr (e : Fin 4) : bracketTrace Y e = 0 := by
      have hz := contracted_upsilon Y e
      simpa [h] using hz.symm
    have hz := h b c d
    simp only [twiceUpsilon, htr, ite_self, sub_zero, add_zero] at hz
    ext i j
    have he := congrArg (fun M : ColorMatrix n => M i j) hz
    simpa [two_nsmul] using he
  · intro h b c d
    simp [twiceUpsilon, bracketTrace, h]

/-- Hilbert-Schmidt norm squared, written in entries to fix the norm convention. -/
def hilbertSchmidtSq {n : ℕ} (A : ColorMatrix n) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

theorem hilbertSchmidtSq_nonneg {n : ℕ} (A : ColorMatrix n) : 0 ≤ hilbertSchmidtSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem hilbertSchmidtSq_eq_zero_iff {n : ℕ} (A : ColorMatrix n) :
    hilbertSchmidtSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j))).1 h i (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (A i j))).1 hi j (Finset.mem_univ _)
    simpa using hj
  · rintro rfl
    simp [hilbertSchmidtSq]

/-- Classical bosonic sextic potential, up to one positive normalization:
    using twice the Υ tensor and omitting the nonzero level-dependent prefactor. -/
def normalizedPotential {n : ℕ} (Y : Fin 4 → ColorMatrix n) : ℝ :=
  ∑ b, ∑ c, ∑ d, hilbertSchmidtSq (twiceUpsilon Y b c d)

theorem potential_zero_iff_triples {n : ℕ} (Y : Fin 4 → ColorMatrix n) :
    normalizedPotential Y = 0 ↔ ∀ c d b, threeBracket (Y c) (Y d) (Y b) = 0 := by
  rw [← upsilon_zero_iff_triples]
  constructor
  · intro h b c d
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Finset.sum_nonneg
      fun c _ => Finset.sum_nonneg fun d _ => hilbertSchmidtSq_nonneg (twiceUpsilon Y b c d))).1 h b (Finset.mem_univ _)
    have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Finset.sum_nonneg
      fun d _ => hilbertSchmidtSq_nonneg (twiceUpsilon Y b c d))).1 hb c (Finset.mem_univ _)
    exact (hilbertSchmidtSq_eq_zero_iff _).1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hilbertSchmidtSq_nonneg (twiceUpsilon Y b c d))).1 hc d (Finset.mem_univ _))
  · intro h
    simp [normalizedPotential, h, hilbertSchmidtSq]

/-- All Gram matrices on the right commute in every classical vacuum. This is
    necessary even before choosing a common color basis. -/
theorem right_grams_commute {n : ℕ} {Y : Fin 4 → ColorMatrix n}
    (hv : normalizedPotential Y = 0) (a b c d : Fin 4) :
    Commute (star (Y a) * Y b) (star (Y c) * Y d) := by
  have ht (i j k : Fin 4) : Y i * star (Y k) * Y j = Y j * star (Y k) * Y i :=
    sub_eq_zero.mp ((potential_zero_iff_triples Y).1 hv i j k)
  have hs := congrArg star (ht c a d)
  simp only [star_mul, star_star] at hs
  change (star (Y a) * Y b) * (star (Y c) * Y d) = _
  calc
    _ = star (Y a) * (Y b * star (Y c) * Y d) := by simp [mul_assoc]
    _ = star (Y a) * (Y d * star (Y c) * Y b) := by rw [ht b d c]
    _ = (star (Y a) * (Y d * star (Y c))) * Y b := by simp [mul_assoc]
    _ = (star (Y c) * (Y d * star (Y a))) * Y b := by rw [hs]
    _ = _ := by simp [mul_assoc]

/-- An arbitrary diagonal N-brane tuple solves the untruncated scalar potential. -/
theorem diagonal_vacuum {n : ℕ} (x : Fin n → C4) :
    normalizedPotential (fun a => Matrix.diagonal (fun i => x i a)) = 0 := by
  apply (potential_zero_iff_triples _).2
  intro c d b
  simp only [threeBracket, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, sub_eq_zero]
  congr 1
  funext i
  ring


/-- Ordered diagonal representatives mapped to the unordered N-brane configuration. -/
def diagonalSpectrum {n : ℕ} (k : ℕ) (x : Fin n → C4) : Sym (Orbifold k) n :=
  ⟨(Finset.univ : Finset (Fin n)).val.map (fun i => Quotient.mk _ (x i)), by simp⟩

/-- Ordered representatives have the same symmetric configuration iff an actual
    permutation and one residual gauge transformation per brane relate them.
    No genericity, noncoincidence, or freeness hypothesis. -/
theorem diagonalSpectrum_eq_iff {n k : ℕ} (x y : Fin n → C4) :
    diagonalSpectrum k x = diagonalSpectrum k y ↔
      ∃ π : Equiv.Perm (Fin n), ∃ g : Fin n → residual k,
        ∀ i, g i • y (π i) = x i := by
  classical
  let f : Fin n → Orbifold k := fun i => Quotient.mk _ (x i)
  let s : Fin n → Orbifold k := fun i => Quotient.mk _ (y i)
  constructor
  · intro h
    have hm : Finset.univ.val.map f = Finset.univ.val.map s := congrArg Subtype.val h
    have he (b : Orbifold k) : Fintype.card {i // f i = b} = Fintype.card {i // s i = b} := by
      have hh := congrArg (Multiset.count b) hm
      simpa only [Fintype.card_subtype, Multiset.count_map, ← Finset.filter_val, Finset.card,
        eq_comm (a := b)] using hh
    let fib (b : Orbifold k) : {i // f i = b} ≃ {i // s i = b} := Fintype.equivOfCardEq (he b)
    let π : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fib
    have hr (i : Fin n) : ∃ g : residual k, g • y (π i) = x i := by
      have hx : f i = s (π i) := (Equiv.ofFiberEquiv_map fib i).symm
      exact Quotient.exact hx
    choose g hg using hr
    exact ⟨π, g, hg⟩
  · rintro ⟨π, g, hg⟩
    have he : f = s ∘ π := funext fun i => Quotient.sound ⟨g i, hg i⟩
    apply Subtype.ext
    change Finset.univ.val.map f = Finset.univ.val.map s
    rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Every symmetric configuration has a tuple of diagonal matter representatives. -/
theorem diagonalSpectrum_surjective (n k : ℕ) :
    Function.Surjective (diagonalSpectrum (n := n) k) := by
  intro t
  let v : List.Vector (Orbifold k) n := ⟨t.val.toList, by simp⟩
  let x : Fin n → C4 := fun i => Quotient.out (v.get i)
  refine ⟨x, Subtype.ext ?_⟩
  change Finset.univ.val.map (fun i => Quotient.mk _ (x i)) = t.val
  simp only [x, Quotient.out_eq, Fin.univ_val_map]
  have hlist : List.ofFn v.get = v.val := by
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
    rfl
  rw [hlist]
  exact t.val.coe_toList

/-- On the diagonal branch, quotienting by independent residual phases and Weyl
    permutations gives exactly the symmetric power, including coincident strata.
    This does not assert every solution is simultaneously diagonalizable. -/
def diagonalOrbitRel (n k : ℕ) : Setoid (Fin n → C4) where
  r x y := ∃ π : Equiv.Perm (Fin n), ∃ g : Fin n → residual k, ∀ i, g i • y (π i) = x i
  iseqv := {
    refl := fun x => (diagonalSpectrum_eq_iff x x).1 rfl
    symm := fun h => (diagonalSpectrum_eq_iff _ _).1 ((diagonalSpectrum_eq_iff _ _).2 h).symm
    trans := fun h₁ h₂ => (diagonalSpectrum_eq_iff _ _).1
      (((diagonalSpectrum_eq_iff _ _).2 h₁).trans ((diagonalSpectrum_eq_iff _ _).2 h₂)) }

def diagonalModuliEquiv (n k : ℕ) : Quotient (diagonalOrbitRel n k) ≃ Sym (Orbifold k) n :=
  let p : Quotient (diagonalOrbitRel n k) → Sym (Orbifold k) n :=
    Quotient.lift (diagonalSpectrum k) (fun x y h => (diagonalSpectrum_eq_iff x y).2 h)
  Equiv.ofBijective p ⟨by
    intro a b
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    intro h
    exact Quotient.sound ((diagonalSpectrum_eq_iff x y).1 h), by
    intro z
    obtain ⟨x, hx⟩ := diagonalSpectrum_surjective n k z
    exact ⟨Quotient.mk _ x, hx⟩⟩

/-- Right-side color Gram matrix and its two real-Hermitian tests. -/
def rightGram {n : ℕ} (Y : Fin 4 → ColorMatrix n) (a b : Fin 4) : ColorMatrix n :=
  star (Y a) * Y b

@[simp] theorem star_rightGram {n : ℕ} (Y : Fin 4 → ColorMatrix n) (a b : Fin 4) :
    star (rightGram Y a b) = rightGram Y b a := by simp [rightGram]

abbrev GramTest := Fin 4 × Fin 4 × Bool

def gramProbe {n : ℕ} (Y : Fin 4 → ColorMatrix n) (q : GramTest) : ColorMatrix n :=
  if q.2.2 then Complex.I • (rightGram Y q.1 q.2.1 - rightGram Y q.2.1 q.1)
  else rightGram Y q.1 q.2.1 + rightGram Y q.2.1 q.1

theorem gramProbe_hermitian {n : ℕ} (Y : Fin 4 → ColorMatrix n) (q : GramTest) :
    (gramProbe Y q).IsHermitian := by
  change star (gramProbe Y q) = gramProbe Y q
  rcases q with ⟨a,b,t⟩
  cases t <;> simp [gramProbe, star_smul, add_comm, neg_smul, sub_eq_add_neg]

theorem gramProbe_commute {n : ℕ} {Y : Fin 4 → ColorMatrix n}
    (hv : normalizedPotential Y = 0) (q s : GramTest) :
    Commute (gramProbe Y q) (gramProbe Y s) := by
  have h (a b c d : Fin 4) : Commute (rightGram Y a b) (rightGram Y c d) :=
    right_grams_commute hv a b c d
  have hs (a b : Fin 4) : Commute (rightGram Y a b) (gramProbe Y s) := by
    rcases s with ⟨c,d,t⟩
    cases t
    · exact (h a b c d).add_right (h a b d c)
    · change _ * (Complex.I • _) = (Complex.I • _) * _
      rw [mul_smul_comm, smul_mul_assoc, ((h a b c d).sub_right (h a b d c)).eq]
  rcases q with ⟨a,b,t⟩
  cases t
  · exact (hs a b).add_left (hs b a)
  · change (Complex.I • _) * _ = _ * (Complex.I • _)
    rw [smul_mul_assoc, mul_smul_comm, ((hs a b).sub_left (hs b a)).eq]

theorem gram_recompose {n : ℕ} (Y : Fin 4 → ColorMatrix n) (a b : Fin 4) :
    rightGram Y a b = (1/2 : ℂ) • gramProbe Y (a,b,false) +
      (-Complex.I/2) • gramProbe Y (a,b,true) := by
  simp only [gramProbe, Bool.false_eq_true, ite_false, ite_true, smul_smul]
  have h : (-Complex.I / 2) * Complex.I = 1 / 2 := by
    rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]
  rw [h]
  module

abbrev ColorSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev colorOp (n : ℕ) : ColorMatrix n ≃ₐ[ℂ] Module.End ℂ (ColorSpace n) :=
  Matrix.toLpLinAlgEquiv 2

/-- A single orthonormal basis diagonalizes all 16 right color Gram matrices
    in *every* zero of the finite-rank scalar potential. Derived also for
    degenerate spectra, via the joint spectral theorem for Hermitian probes. -/
theorem joint_right_gram_basis {n : ℕ} {Y : Fin 4 → ColorMatrix n}
    (hv : normalizedPotential Y = 0) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (ColorSpace n),
      ∀ (i : Fin n) (a c : Fin 4), ∃ eigenval : ℂ,
        colorOp n (rightGram Y a c) (b i) = eigenval • b i := by
  classical
  let T : GramTest → Module.End ℂ (ColorSpace n) := fun q => colorOp n (gramProbe Y q)
  have hT (q : GramTest) : (T q).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 (gramProbe_hermitian Y q)
  have hC : Pairwise (fun q r => Commute (T q) (T r)) :=
    fun q r _ => (gramProbe_commute hv q r).map (colorOp n)
  let V (χ : GramTest → ℂ) := ⨅ j, Module.End.eigenspace (T j) (χ j)
  have hi : DirectSum.IsInternal V := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT hC
  have ho := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  have hn : Module.finrank ℂ (ColorSpace n) = n := by simp [ColorSpace]
  let S := {χ | V χ ≠ ⊥}
  have hS : S.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hi.submodule_iSupIndep
  letI : Fintype S := hS.fintype
  have hi' : DirectSum.IsInternal (fun χ : S => V χ.val) := DirectSum.isInternal_ne_bot_iff.mpr hi
  have ho' : OrthogonalFamily ℂ (fun χ : S => V χ.val) (fun χ => (V χ.val).subtypeₗᵢ) :=
    ho.comp Subtype.coe_injective
  let b := hi'.subordinateOrthonormalBasis hn ho'
  let χ (i : Fin n) : GramTest → ℂ := (hi'.subordinateOrthonormalBasisIndex hn i ho').val
  have hb (i : Fin n) (q : GramTest) : T q (b i) = χ i q • b i := by
    have mem : b i ∈ V (χ i) := hi'.subordinateOrthonormalBasis_subordinate hn i ho'
    exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp mem q)
  refine ⟨b, fun i a c => ⟨(1/2 : ℂ) * χ i (a,c,false) + (-Complex.I/2) * χ i (a,c,true), ?_⟩⟩
  rw [gram_recompose, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply]
  rw [show colorOp n (gramProbe Y (a,c,false)) (b i) = _ from hb i (a,c,false),
      show colorOp n (gramProbe Y (a,c,true)) (b i) = _ from hb i (a,c,true)]
  simp only [smul_smul, add_smul]


/-- The color Gram operator represents the inner product of two scalar images. -/
theorem color_gram_inner {n : ℕ} (Y : Fin 4 → ColorMatrix n) (a c : Fin 4)
    (x y : ColorSpace n) :
    inner ℂ (colorOp n (Y a) x) (colorOp n (Y c) y) =
      inner ℂ x (colorOp n (rightGram Y a c) y) := by
  have h (Z : ColorMatrix n) : colorOp n (star Z) = (colorOp n Z).adjoint :=
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint Z
  rw [rightGram, map_mul, Module.End.mul_apply, h, LinearMap.adjoint_inner_right]

/-- Simultaneous biunitary singular-direction decomposition of all four scalar
    matrices in a zero of the classical potential. Common right zero directions
    and degenerate Gram spectra are allowed; the two bases need not agree. -/
theorem vacuum_biunitary_normal_form {n : ℕ} {Y : Fin 4 → ColorMatrix n}
    (hv : normalizedPotential Y = 0) :
    ∃ u v : OrthonormalBasis (Fin n) ℂ (ColorSpace n), ∃ y : Fin 4 → Fin n → ℂ,
      ∀ a i, colorOp n (Y a) (u i) = y a i • v i := by
  classical
  obtain ⟨u, hu⟩ := joint_right_gram_basis hv
  choose eig he using hu
  let A (a : Fin 4) := colorOp n (Y a)
  have ratio (i : Fin n) (a c : Fin 4) :
      eig i c c • A a (u i) = eig i c a • A c (u i) := by
    have h : Y a * rightGram Y c c = Y c * rightGram Y c a := by
      simpa [threeBracket, rightGram, mul_assoc, sub_eq_zero] using
        ((potential_zero_iff_triples _).1 hv a c c)
    have h' := congrArg (fun M : ColorMatrix n => colorOp n M (u i)) h
    simpa only [map_mul, Module.End.mul_apply, he, map_smul] using h'
  have he_ne (i : Fin n) (a : Fin 4) (h : A a (u i) ≠ 0) : eig i a a ≠ 0 := by
    intro hz
    have h' := color_gram_inner Y a a (u i) (u i)
    rw [he, hz, zero_smul, inner_zero_right] at h'
    exact h (inner_self_eq_zero.mp h')
  have cross (i j : Fin n) (hij : i ≠ j) (a c : Fin 4) :
      inner ℂ (A a (u i)) (A c (u j)) = 0 := by
    rw [show inner ℂ (A a (u i)) (A c (u j)) = _ from color_gram_inner Y a c (u i) (u j),
      he, inner_smul_right, u.inner_eq_zero hij, mul_zero]
  let s : Set (Fin n) := {i | ∃ a, A a (u i) ≠ 0}
  let pick (i : Fin n) : Fin 4 := if h : i ∈ s then Classical.choose h else 0
  let w (i : Fin n) := A (pick i) (u i)
  have hw (i : Fin n) (h : i ∈ s) : w i ≠ 0 := by
    simp only [w, pick, dif_pos h]
    exact Classical.choose_spec h
  let v₀ (i : Fin n) := (‖w i‖⁻¹ : ℂ) • w i
  have hon : Orthonormal ℂ (s.domRestrict v₀) := by
    constructor
    · intro i
      exact norm_smul_inv_norm (hw i i.property)
    · intro i j hij
      have hij' : (i : Fin n) ≠ (j : Fin n) := fun h => hij (Subtype.ext h)
      change inner ℂ ((‖w i‖⁻¹ : ℂ) • w i) ((‖w j‖⁻¹ : ℂ) • w j) = 0
      rw [inner_smul_left, inner_smul_right, show inner ℂ (w i) (w j) = 0 from
        cross i j hij' (pick i) (pick j)]
      simp
  obtain ⟨v, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp [ColorSpace])
  have expr (a : Fin 4) (i : Fin n) : ∃ z : ℂ, A a (u i) = z • v i := by
    by_cases hi : i ∈ s
    · let c := pick i
      have hcc : eig i c c ≠ 0 := he_ne i c (hw i hi)
      have hnorm : (‖w i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hw i hi)
      refine ⟨((eig i c c)⁻¹ * eig i c a) * (‖w i‖ : ℂ), ?_⟩
      have h := congrArg (fun d : ColorSpace n => (eig i c c)⁻¹ • d) (ratio i a c)
      rw [hb i hi]
      dsimp only [v₀]
      simpa only [smul_smul, inv_mul_cancel₀ hcc, one_smul, mul_assoc,
        mul_inv_cancel₀ hnorm, mul_one] using h
    · have hz : A a (u i) = 0 := by
        by_contra h
        exact hi ⟨a,h⟩
      exact ⟨0, by simp [hz]⟩
  choose y hy using expr
  exact ⟨u,v,y,hy⟩

/-- Matrix statement of the simultaneous normal form in the two orthonormal
    color bases; it is essential that the same two bases work for every flavor. -/
theorem vacuum_simultaneously_diagonal {n : ℕ} {Y : Fin 4 → ColorMatrix n}
    (hv : normalizedPotential Y = 0) :
    ∃ u v : OrthonormalBasis (Fin n) ℂ (ColorSpace n), ∃ y : Fin 4 → Fin n → ℂ,
      ∀ a, LinearMap.toMatrix u.toBasis v.toBasis (colorOp n (Y a)) = Matrix.diagonal (y a) := by
  classical
  obtain ⟨u,v,y,h⟩ := vacuum_biunitary_normal_form hv
  refine ⟨u,v,y,fun a => ?_⟩
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, h, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases hij : i = j
  · subst i
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, hij, Ne.symm hij]

/-- The *full classical matrix zero locus* is exactly the union of the actual
    U(N)×U(N) gauge orbits of diagonal scalar tuples. The equivalence does not
    yet add the topological degrees of freedom of the Chern–Simons gauge fields. -/
theorem vacuum_iff_unitary_orbit_diagonal {n : ℕ} (Y : Fin 4 → ColorMatrix n) :
    normalizedPotential Y = 0 ↔
      ∃ (p : UN n × UN n) (x : Fin n → C4),
        ∀ a, Y a = bifundamental p (Matrix.diagonal (fun i => x i a)) := by
  classical
  constructor
  · intro hv
    obtain ⟨u,v,y,h⟩ := vacuum_simultaneously_diagonal hv
    let e := EuclideanSpace.basisFun (Fin n) ℂ
    let l : UN n := ⟨e.toBasis.toMatrix v.toBasis, e.toMatrix_orthonormalBasis_mem_unitary v⟩
    let r : UN n := ⟨u.toBasis.toMatrix e.toBasis, u.toMatrix_orthonormalBasis_mem_unitary e⟩
    refine ⟨(l,star r),fun i a => y a i,fun a => ?_⟩
    change Y a = e.toBasis.toMatrix v.toBasis * Matrix.diagonal (y a) *
      star (star (u.toBasis.toMatrix e.toBasis))
    rw [star_star, ← h a, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    change Y a = LinearMap.toMatrix e.toBasis e.toBasis (Matrix.toLin e.toBasis e.toBasis (Y a))
    simp
  · rintro ⟨p,x,h⟩
    apply (potential_zero_iff_triples _).2
    intro a b c
    rw [h a, h b, h c, bracket_covariant]
    have ht := (potential_zero_iff_triples _).1 (diagonal_vacuum x) a b c
    rw [ht]
    simp [bifundamental]

/-- A single four-component row is determined by its flavor Gram matrix up to
    one unit complex phase, including the zero row. -/
theorem scalar_gram_phase (x y : C4)
    (h : ∀ a b, star (x a) * x b = star (y a) * y b) :
    ∃ g : Circle, g • y = x := by
  classical
  have hnorm (a : Fin 4) : ‖x a‖ = ‖y a‖ := by
    have hn := congrArg norm (h a a)
    simp only [norm_mul, norm_star] at hn
    nlinarith only [hn, norm_nonneg (x a), norm_nonneg (y a)]
  by_cases all : ∀ a, y a = 0
  · refine ⟨1, ?_⟩
    rw [one_smul]
    funext a
    have hx : x a = 0 := norm_eq_zero.mp (by rw [hnorm, all a, norm_zero])
    rw [hx, all a]
  push_neg at all
  obtain ⟨a, ha⟩ := all
  let z := x a / y a
  have hz : ‖z‖ = 1 := by simp [z, norm_div, hnorm, norm_ne_zero_iff.mpr ha]
  refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz⟩,?_⟩
  funext b
  change x a / y a * y b = x b
  suffices hmul : x b * y a = x a * y b by
    rw [div_mul_eq_mul_div, div_eq_iff ha]
    exact hmul.symm
  apply mul_left_cancel₀ (show star (y a) ≠ 0 by simpa using ha)
  calc
    _ = (star (y a) * y a) * x b := by ring
    _ = (star (x a) * x a) * x b := by rw [h a a]
    _ = x a * (star (x a) * x b) := by ring
    _ = x a * (star (y a) * y b) := by rw [h a b]
    _ = _ := by ring

/-- The determinant expansion pairs *all* row labels to distinct column labels
    by nonzero entries, even if the unitary change of basis mixes an entire
    degenerate eigenspace. -/
theorem unitary_nonzero_matching {n : ℕ} (r : UN n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, r.val i (π i) ≠ 0 := by
  classical
  have hd : r.val.det ≠ 0 := by
    have h := congrArg Matrix.det (Matrix.UnitaryGroup.star_mul_self r)
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz
    simp [hz] at h
  have ex : ∃ σ : Equiv.Perm (Fin n), ∀ j, r.val (σ j) j ≠ 0 := by
    by_contra! h
    apply hd
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨j,hj⟩ := h σ
    rw [Finset.prod_eq_zero (f := fun i => r.val (σ i) i) (Finset.mem_univ j) hj, smul_zero]
  obtain ⟨σ,hσ⟩ := ex
  exact ⟨σ.symm,fun i => by simpa using hσ (σ.symm i)⟩

/-- Intertwining equation for every right color Gram matrix. -/
theorem gram_right_intertwine {n : ℕ} (p : UN n × UN n) (X Y : ColorMatrix n) :
    star (bifundamental p X) * bifundamental p Y * p.2.val = p.2.val * (star X * Y) := by
  simp only [bifundamental, star_mul, star_star]
  calc
    _ = p.2.val * star X * (star p.1.val * p.1.val) * Y * (star p.2.val * p.2.val) := by
      simp only [mul_assoc]
    _ = _ := by simp only [Matrix.UnitaryGroup.star_mul_self, mul_one, mul_assoc]

def permUnitary {n : ℕ} (π : Equiv.Perm (Fin n)) : UN n := ⟨π.permMatrix ℂ, by
  apply Matrix.mem_unitaryGroup_iff'.2
  simp [Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]⟩

def phaseUnitary {n : ℕ} (g : Fin n → Circle) : UN n := ⟨Matrix.diagonal (fun i => (g i : ℂ)), by
  apply Matrix.diagonal_mem_unitary.2
  apply Pi.mem_unitary_iff.mpr
  intro i
  apply Unitary.mem_iff_star_mul_self.mpr
  change star (g i : ℂ) * (g i : ℂ) = 1
  rw [show star (g i : ℂ) = ((g i)⁻¹ : Circle) from (Circle.coe_inv_eq_conj _).symm]
  simp⟩

theorem perm_conjugate_diagonal {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    (permUnitary π).val * Matrix.diagonal x * star (permUnitary π).val =
      Matrix.diagonal (fun i => x (π i)) := by
  change π.toPEquiv.toMatrix * Matrix.diagonal x * (π.permMatrix ℂ).conjTranspose = _
  rw [Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  by_cases h : i = j <;> simp [Matrix.submatrix_apply, Matrix.diagonal_apply, h]

/-- Uniqueness of the finite-N classical scalar normal form. Two diagonal
    tuples are on the same U(N)×U(N) orbit iff their four-vectors differ by one
    continuous phase per color and an overall permutation. This holds at every
    collision stratum, not only for distinct vacuum expectation values. -/
theorem unitary_orbit_diagonal_iff {n : ℕ} (x y : Fin n → C4) :
    (∃ p : UN n × UN n, ∀ a, Matrix.diagonal (fun i => x i a) =
      bifundamental p (Matrix.diagonal (fun j => y j a))) ↔
    ∃ π : Equiv.Perm (Fin n), ∃ g : Fin n → Circle, ∀ i, g i • y (π i) = x i := by
  classical
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨π,hπ⟩ := unitary_nonzero_matching p.2
    have hm (a b : Fin 4) :
        Matrix.diagonal (fun i => star (x i a) * x i b) * p.2.val =
          p.2.val * Matrix.diagonal (fun i => star (y i a) * y i b) := by
      have q := gram_right_intertwine p (Matrix.diagonal (fun j => y j a))
        (Matrix.diagonal (fun j => y j b))
      rw [← h a, ← h b] at q
      simpa only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Pi.star_apply] using q
    have per (i : Fin n) : ∃ g : Circle, g • y (π i) = x i := by
      apply scalar_gram_phase
      intro a b
      have hij := congrArg (fun M : ColorMatrix n => M i (π i)) (hm a b)
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      exact mul_right_cancel₀ (hπ i) (hij.trans (mul_comm _ _))
    choose g hg using per
    exact ⟨π,g,hg⟩
  · rintro ⟨π,g,h⟩
    refine ⟨(phaseUnitary g * permUnitary π,permUnitary π),fun a => ?_⟩
    change Matrix.diagonal (fun i => x i a) =
      ((phaseUnitary g).val * (permUnitary π).val) * _ * star (permUnitary π).val
    calc
      _ = (phaseUnitary g).val * Matrix.diagonal (fun i => y (π i) a) := by
        change _ = Matrix.diagonal (fun i => (g i : ℂ)) * Matrix.diagonal (fun i => y (π i) a)
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        exact (congrFun (h i) a).symm
      _ = _ := by rw [← perm_conjugate_diagonal π (fun i => y i a)]; simp only [mul_assoc]

/-- Diagonal U(1)ᴺ matter plus its N compact dual photons, with independent
    relative gauge phases and Weyl permutations. This low-energy gauge law is
    the physical input; at a collision no off-diagonal gauge-field integration
    is claimed. -/
def diagonalPhotonRel (n k : ℕ) : Setoid (Fin n → Extended k) where
  r x y := ∃ π : Equiv.Perm (Fin n), ∃ g : Fin n → Circle, ∀ i, g i • y (π i) = x i
  iseqv := {
    refl := fun x => ⟨Equiv.refl _, fun _ => 1, fun i => one_smul _ (x i)⟩
    symm := by
      rintro x y ⟨π,g,h⟩
      refine ⟨π.symm,fun i => (g (π.symm i))⁻¹,fun i => ?_⟩
      rw [← h (π.symm i), inv_smul_smul, π.apply_symm_apply]
    trans := by
      rintro x y z ⟨π,g,h⟩ ⟨σ,f,q⟩
      exact ⟨π.trans σ,fun i => g i * f (π i), fun i => by
        rw [Equiv.trans_apply, mul_smul, q, h]⟩ }

/-- The unit-dual-photon slice has precisely the level-k residual gauge group
    and Weyl permutations, even when two diagonal entries coincide. -/
theorem diagonal_photon_slice_iff {n k : ℕ} (x y : Fin n → C4) :
    diagonalPhotonRel n k (fun i => slice k (x i)) (fun i => slice k (y i)) ↔
      diagonalOrbitRel n k x y := by
  constructor
  · rintro ⟨π,g,h⟩
    have hr (i : Fin n) : ∃ f : residual k, f • y (π i) = x i :=
      (slice_orbit_iff k (x i) (y (π i))).1 ⟨g i,h i⟩
    choose f hf using hr
    exact ⟨π,f,hf⟩
  · rintro ⟨π,f,h⟩
    have hr (i : Fin n) : ∃ g : Circle, g • slice k (y (π i)) = slice k (x i) :=
      (slice_orbit_iff k (x i) (y (π i))).2 ⟨f i,h i⟩
    choose g hg using hr
    exact ⟨π,g,hg⟩

def diagonalPhotonSliceMap (n k : ℕ) :
    Quotient (diagonalOrbitRel n k) → Quotient (diagonalPhotonRel n k) :=
  Quotient.map (fun x i => slice k (x i)) (fun x y h => (diagonal_photon_slice_iff x y).2 h)

theorem diagonalPhotonSliceMap_bijective (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Function.Bijective (diagonalPhotonSliceMap n k) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    intro h
    exact Quotient.sound ((diagonal_photon_slice_iff x y).1 (Quotient.exact h))
  · intro z
    induction z using Quotient.inductionOn with | _ z =>
    choose g hg using fun i : Fin n => photon_root hk (z i).photon
    refine ⟨Quotient.mk _ (fun i => g i • (z i).matter), Quotient.sound ?_⟩
    refine ⟨Equiv.refl _,g,fun i => Extended.ext rfl ?_⟩
    change (z i).photon / g i ^ k = 1
    simp [hg i]

/-- Set-level symmetric-product theorem directly from the diagonal
    matter/dual-photon gauge action, not a symmetric product stipulated as its
    input. It includes repeated points and arbitrary photon values. -/
def diagonalABJMModuliEquiv (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Quotient (diagonalPhotonRel n k) ≃ Sym (Orbifold k) n :=
  (Equiv.ofBijective _ (diagonalPhotonSliceMap_bijective n hk)).symm.trans (diagonalModuliEquiv n k)

/-- Holomorphic polynomial functions unchanged by the actual residual gauge
    action. Defined by equality of evaluations, not by a congruence condition. -/
def invariantPolynomials (k : ℕ) : Submodule ℂ Coordinates where
  carrier := {p | ∀ (g : residual k) (x : C4),
    MvPolynomial.aeval (g • x) p = (MvPolynomial.aeval x p : ℂ)}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq g x
    simp only [map_add, hp g x, hq g x]
  smul_mem' := by
    intro z p hp g x
    simp only [map_smul, hp g x]

def homogeneousInvariants (k d : ℕ) : Submodule ℂ Coordinates :=
  MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d ⊓ invariantPolynomials k

theorem homogeneousInvariants_eq (k d : ℕ) [NeZero k] :
    homogeneousInvariants k d =
      if k ∣ d then MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d else ⊥ := by
  have hom {p : Coordinates} (h : p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d)
      (e : Fin 4 →₀ ℕ) (he : p.coeff e ≠ 0) : e.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact h he
  split_ifs with hd
  · apply inf_eq_left.mpr
    intro p hp
    apply (coordinate_selection_rule k p).2
    intro e he
    rwa [hom hp e he]
  · refine le_antisymm (fun p hp => ?_) bot_le
    change p = 0
    apply MvPolynomial.ext
    intro e
    change p.coeff e = 0
    have hh : p ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d := hp.1
    have hi := (coordinate_selection_rule k p).1 hp.2
    by_contra he
    have hn : p.coeff e ≠ 0 := by simpa only [MvPolynomial.coeff_zero] using he
    exact hd ((hom hh e hn) ▸ hi e hn)

theorem four_variable_homogeneous_rank (d : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 4) ℂ d) =
      (d + 3).choose 3 := by
  classical
  let S := {e : Fin 4 →₀ ℕ | e.degree = d}
  let b : Sym (Fin 4) d ≃ S := Sym.equivNatSum (Fin 4) d
  letI : Fintype S := Fintype.ofEquiv (Sym (Fin 4) d) b
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (MvPolynomial.restrictSupport ℂ S) = _
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ S),
    ← Fintype.card_congr b, Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  have eq : 4 + d - 1 = d + 3 := by omega
  rw [eq]
  simpa using (Nat.choose_symm (n := d + 3) (k := d) (by omega)).symm

/-- Hilbert function of the level-k Abelian holomorphic orbifold coordinate
    sector. This counts actual invariant homogeneous polynomials, not all local
    operators of the interacting SCFT. -/
theorem orbifold_holomorphic_hilbert_function (k d : ℕ) [NeZero k] :
    Module.finrank ℂ (homogeneousInvariants k d) =
      if k ∣ d then (d + 3).choose 3 else 0 := by
  by_cases hd : k ∣ d
  · rw [if_pos hd]
    have eq := (homogeneousInvariants_eq k d).trans (if_pos hd)
    exact (congrArg (fun S : Submodule ℂ Coordinates => Module.finrank ℂ S) eq).trans
      (four_variable_homogeneous_rank d)
  · rw [if_neg hd]
    have eq := (homogeneousInvariants_eq k d).trans (if_neg hd)
    exact (congrArg (fun S : Submodule ℂ Coordinates => Module.finrank ℂ S) eq).trans (finrank_bot ℂ Coordinates)

/-- The classical Abelian matter/photon field space has the ordinary product
    topology on ℂ⁴ × U(1), not the topology transported from the desired quotient. -/
def extendedPair (k : ℕ) : Extended k ≃ C4 × Circle where
  toFun z := (z.matter,z.photon)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : ℕ) : TopologicalSpace (Extended k) :=
  TopologicalSpace.induced (extendedPair k) inferInstance

def extendedPairHomeomorph (k : ℕ) : Extended k ≃ₜ C4 × Circle :=
  (extendedPair k).toHomeomorphOfIsInducing ⟨rfl⟩

/-- Preliminary global shear; unlike choosing specific k-th roots, this is
    continuous at every point. -/
def phaseShear : C4 × Circle ≃ₜ C4 × Circle where
  toFun p := (p.2⁻¹ • p.1, p.2)
  invFun p := (p.2 • p.1, p.2)
  left_inv := by rintro ⟨x,g⟩; simp
  right_inv := by rintro ⟨x,g⟩; simp
  continuous_toFun := (continuous_snd.inv.smul continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_snd.smul continuous_fst).prodMk continuous_snd

/-- The slice map is a quotient map. The parametrization is the composite
    shear, k-th power, and coordinate change. Compactness of U(1) makes the
    k-th power proper; we do not require a global continuous root choice. -/
theorem sliceMap_isQuotientMap {k : ℕ} (hk : 0 < k) :
    Topology.IsQuotientMap (sliceMap k) := by
  letI : Setoid C4 := MulAction.orbitRel (residual k) C4
  letI : Setoid (Extended k) := MulAction.orbitRel Circle (Extended k)
  let pow : Circle → Circle := fun t => t ^ k
  have hp : IsProperMap pow := (continuous_id.pow k (M := Circle)).isProperMap
  have hprod : Topology.IsQuotientMap (Prod.map (id : C4 → C4) pow) := by
    have hpp := (isProperMap_id (X := C4)).prodMap hp
    exact hpp.isClosedMap.isQuotientMap hpp.continuous
      (Function.surjective_id.prodMap (photon_root hk))
  let P : C4 × Circle → Extended k :=
    (extendedPairHomeomorph k).symm ∘ (Prod.map id pow) ∘ phaseShear
  have hP : Topology.IsQuotientMap P :=
    (extendedPairHomeomorph k).symm.isQuotientMap.comp (hprod.comp phaseShear.isQuotientMap)
  let Q : C4 × Circle → Orbifold k := Quotient.mk' ∘ Prod.fst
  have hQ : Topology.IsQuotientMap Q := isQuotientMap_quotient_mk'.comp isQuotientMap_fst
  apply hQ.of_comp_isQuotientMap
  have eq : sliceMap k ∘ Q = Quotient.mk' ∘ P := by
    funext ⟨x,t⟩
    apply Eq.symm
    apply Quotient.sound
    change ∃ g : Circle, g • slice k x = ⟨t⁻¹ • x,t^k⟩
    refine ⟨t⁻¹, Extended.ext rfl ?_⟩
    change (1 : Circle)/(t⁻¹)^k = t^k
    simp
  rw [eq]
  exact isQuotientMap_quotient_mk'.comp hP

/-- With the original field-space product topology and the two standard
    quotient topologies, the gauge-fixed identification C⁴/μₖ is a genuine
    homeomorphism, including at the singular origin. -/
def rankOneModuliHomeomorph {k : ℕ} (hk : 0 < k) : GaugeVacua k ≃ₜ Orbifold k :=
  ((isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨sliceMap_isQuotientMap hk,(sliceMap_bijective hk).1⟩).homeomorph (sliceMap k)).symm

/-- The usual topological symmetric power: its topology is explicitly the
    quotient topology of the ordered power by reordering. It is defined for
    arbitrary spaces, independently of the ABJM gauge action. -/
def SymmetricPowerSpace (X : Type*) (n : ℕ) := Sym X n

def forgetOrdering {X : Type*} {n : ℕ} (v : Fin n → X) : SymmetricPowerSpace X n :=
  ⟨(Finset.univ : Finset (Fin n)).val.map v, by simp⟩

instance {X : Type*} [TopologicalSpace X] (n : ℕ) : TopologicalSpace (SymmetricPowerSpace X n) :=
  TopologicalSpace.coinduced (forgetOrdering (X := X) (n := n)) inferInstance

theorem forgetOrdering_surjective (X : Type*) (n : ℕ) :
    Function.Surjective (forgetOrdering (X := X) (n := n)) := by
  intro t
  let v : List.Vector X n := ⟨t.val.toList, by simpa only [Multiset.length_toList] using t.property⟩
  refine ⟨v.get, Subtype.ext ?_⟩
  change Finset.univ.val.map v.get = t.val
  rw [Fin.univ_val_map]
  have hl : List.ofFn v.get = v.val := by
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
    rfl
  rw [hl]
  exact t.val.coe_toList

theorem forgetOrdering_eq_iff {X : Type*} {n : ℕ} (x y : Fin n → X) :
    forgetOrdering x = forgetOrdering y ↔ ∃ π : Equiv.Perm (Fin n), ∀ i, x i = y (π i) := by
  classical
  constructor
  · intro h
    have hm : Finset.univ.val.map x = Finset.univ.val.map y := congrArg Subtype.val h
    have he (a : X) : Fintype.card {i // x i = a} = Fintype.card {i // y i = a} := by
      have hh := congrArg (Multiset.count a) hm
      simpa only [Fintype.card_subtype, Multiset.count_map, ← Finset.filter_val, Finset.card,
        eq_comm (a := a)] using hh
    let f (a : X) : {i // x i = a} ≃ {i // y i = a} := Fintype.equivOfCardEq (he a)
    exact ⟨Equiv.ofFiberEquiv f,fun i => (Equiv.ofFiberEquiv_map f i).symm⟩
  · rintro ⟨π,h⟩
    have he : x = y ∘ π := funext h
    apply Subtype.ext
    change Finset.univ.val.map x = Finset.univ.val.map y
    rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem forgetOrdering_isQuotientMap (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Topology.IsQuotientMap (forgetOrdering (X := X) (n := n)) :=
  ⟨⟨rfl⟩,forgetOrdering_surjective X n⟩

instance (k : ℕ) : ContinuousConstSMul Circle (Extended k) where
  continuous_const_smul g := by
    apply (extendedPairHomeomorph k).isInducing.continuous_iff.mpr
    have hp := (extendedPairHomeomorph k).continuous
    change Continuous (fun z : Extended k => (g • z.matter, z.photon / g^k))
    exact (continuous_const.smul (continuous_fst.comp hp)).prodMk
      ((continuous_snd.comp hp).div_const _)

/-- Natural symmetric representative from arbitrary fields, using the genuine
    one-brane homeomorphism pointwise before forgetting brane labels. -/
def diagonalTopologicalSpectrum {n k : ℕ} (hk : 0 < k) (z : Fin n → Extended k) :
    SymmetricPowerSpace (Orbifold k) n :=
  forgetOrdering (fun i => rankOneModuliHomeomorph hk (Quotient.mk _ (z i)))

theorem diagonalTopologicalSpectrum_eq_iff {n k : ℕ} (hk : 0 < k) (x y : Fin n → Extended k) :
    diagonalTopologicalSpectrum hk x = diagonalTopologicalSpectrum hk y ↔ diagonalPhotonRel n k x y := by
  rw [diagonalTopologicalSpectrum, diagonalTopologicalSpectrum, forgetOrdering_eq_iff]
  constructor
  · rintro ⟨π,h⟩
    have hr (i : Fin n) : ∃ g : Circle, g • y (π i) = x i :=
      Quotient.exact ((rankOneModuliHomeomorph hk).injective (h i))
    choose g hg using hr
    exact ⟨π,g,hg⟩
  · rintro ⟨π,g,h⟩
    exact ⟨π,fun i => congrArg (rankOneModuliHomeomorph hk)
      (Quotient.sound (show (MulAction.orbitRel Circle (Extended k)) (x i) (y (π i)) from
        ⟨g i,h i⟩))⟩

theorem diagonalTopologicalSpectrum_isQuotientMap (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Topology.IsQuotientMap (diagonalTopologicalSpectrum (n := n) hk) := by
  let f : Extended k → Orbifold k := rankOneModuliHomeomorph hk ∘ Quotient.mk _
  have hf : IsOpenQuotientMap f := (rankOneModuliHomeomorph hk).isOpenQuotientMap.comp
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Circle) (T := Extended k))
  exact (forgetOrdering_isQuotientMap (Orbifold k) n).comp
    (IsOpenQuotientMap.piMap (fun _ : Fin n => hf)).isQuotientMap

/-- The physical diagonal matter/compact-photon quotient is homeomorphic to
    the actual topological symmetric power Symⁿ(C⁴/μₖ), not just equipotent to
    it. The topology at coincident branes is included. -/
def diagonalABJMModuliHomeomorph (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Quotient (diagonalPhotonRel n k) ≃ₜ SymmetricPowerSpace (Orbifold k) n := by
  let D := Quotient.lift (diagonalTopologicalSpectrum (n := n) hk)
    (fun x y h => (diagonalTopologicalSpectrum_eq_iff hk x y).2 h)
  letI : Setoid (Fin n → Extended k) := diagonalPhotonRel n k
  have hq : Topology.IsQuotientMap D := isQuotientMap_quotient_mk'.of_comp_isQuotientMap
    (diagonalTopologicalSpectrum_isQuotientMap n hk)
  have hi : Function.Injective D := by
    intro x y
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    intro h
    exact Quotient.sound ((diagonalTopologicalSpectrum_eq_iff hk x y).1 h)
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hq,hi⟩).homeomorph D

/-! ### The holomorphic polynomial sector of transverse ℝ⁸ -/

abbrev RealEight := Bool × Fin 4
abbrev AmbientPolynomial := MvPolynomial RealEight ℂ

/-- The polynomial `xⱼ+i yⱼ` in eight real-coordinate symbols. The coefficients
    of these complex-valued functions remain complex. -/
def holVar (j : Fin 4) : AmbientPolynomial :=
  MvPolynomial.X (false,j) + MvPolynomial.C Complex.I * MvPolynomial.X (true,j)

def holomorphicLift : Coordinates →ₐ[ℂ] AmbientPolynomial := MvPolynomial.aeval holVar

def jacobianFactor (b : Bool) : ℂ := if b then Complex.I else 1

theorem holVar_pderiv (b : Bool) (i j : Fin 4) :
    MvPolynomial.pderiv (b,i) (holVar j) =
      if j = i then MvPolynomial.C (jacobianFactor b) else 0 := by
  classical
  cases b <;> by_cases h : j = i <;>
    simp [holVar, jacobianFactor, MvPolynomial.pderiv_X, Pi.single_apply, h, Ne.symm]

/-- A polynomial chain rule for the actual embedding z=x+i y. -/
theorem holomorphicLift_pderiv (b : Bool) (i : Fin 4) (p : Coordinates) :
    MvPolynomial.pderiv (b,i) (holomorphicLift p) =
      MvPolynomial.C (jacobianFactor b) * holomorphicLift (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [holomorphicLift]
  | add f g hf hg =>
    simp only [map_add, hf, hg, mul_add]
  | mul_X f j hf =>
    have hX : holomorphicLift (MvPolynomial.X j) = holVar j := MvPolynomial.aeval_X _ _
    rw [map_mul, MvPolynomial.pderiv_mul, hf, hX, holVar_pderiv, MvPolynomial.pderiv_mul,
      map_add, map_mul, map_mul, hX]
    by_cases h : j = i
    · subst j
      simp
      ring
    · simp [h, MvPolynomial.pderiv_X_of_ne h]
      ring

def flatLaplacian (p : AmbientPolynomial) : AmbientPolynomial :=
  ∑ j : RealEight, MvPolynomial.pderiv j (MvPolynomial.pderiv j p)

/-- All holomorphic coordinate polynomials are harmonic for the eight-real-
    dimensional Euclidean polynomial Laplacian; this is derived, not assumed. -/
theorem holomorphic_lift_harmonic (p : Coordinates) : flatLaplacian (holomorphicLift p) = 0 := by
  have hpair (i : Fin 4) : MvPolynomial.pderiv (false,i)
      (MvPolynomial.pderiv (false,i) (holomorphicLift p)) +
      MvPolynomial.pderiv (true,i) (MvPolynomial.pderiv (true,i) (holomorphicLift p)) = 0 := by
    simp only [holomorphicLift_pderiv, MvPolynomial.pderiv_C_mul]
    simp [jacobianFactor, ← mul_assoc, ← map_mul, Complex.I_mul_I]
  rw [flatLaplacian, Fintype.sum_prod_type, Fintype.sum_bool]
  simpa only [← Finset.sum_add_distrib, add_comm] using
    Finset.sum_eq_zero (s := Finset.univ) (fun i _ => hpair i)

theorem holomorphicLift_homogeneous {d : ℕ} {p : Coordinates} (h : p.IsHomogeneous d) :
    (holomorphicLift p).IsHomogeneous d := by
  have hv (i : Fin 4) : (holVar i).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X ℂ (false,i)).add
      ((MvPolynomial.isHomogeneous_X ℂ (true,i)).C_mul _)
  simpa [holomorphicLift] using h.aeval holVar hv

/-- Infinitesimal rotation xᵢ∂ⱼ−xⱼ∂ᵢ in the eight real transverse coordinates. -/
def planeRotation (i j : RealEight) (p : AmbientPolynomial) : AmbientPolynomial :=
  MvPolynomial.X i * MvPolynomial.pderiv j p - MvPolynomial.X j * MvPolynomial.pderiv i p

/-- Positive angular Casimir in the polynomial realization: minus one-half
    the sum of squares over *ordered* pairs of Euclidean rotation generators. -/
def sphereCasimir (p : AmbientPolynomial) : AmbientPolynomial :=
  -(MvPolynomial.C (1/2 : ℂ) * ∑ i : RealEight, ∑ j : RealEight, planeRotation i j (planeRotation i j p))

theorem sum_div_rotation (i : RealEight) (p : AmbientPolynomial) :
    (∑ j : RealEight, MvPolynomial.pderiv j (planeRotation i j p)) =
      MvPolynomial.pderiv i p + MvPolynomial.X i * flatLaplacian p -
        ((8 : AmbientPolynomial) * MvPolynomial.pderiv i p +
          ∑ j : RealEight, MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
  classical
  simp only [planeRotation, map_sub, MvPolynomial.pderiv_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, MvPolynomial.pderiv_X_self, one_mul]
  simp [MvPolynomial.pderiv_X, Pi.single_apply, ite_mul, Finset.sum_ite_eq, flatLaplacian,
    Finset.mul_sum, RealEight, nsmul_eq_mul]

/-- Degree-d harmonic ambient polynomials have angular Casimir d(d+6).
    The differential operator is the sum of squares of the actual rotation
    generators, not one defined to give the target eigenvalue. -/
theorem sphereCasimir_harmonic_homogeneous (d : ℕ) (p : AmbientPolynomial)
    (hh : flatLaplacian p = 0) (hd : p.IsHomogeneous d) :
    sphereCasimir p = ((d * (d + 6) : ℕ) : AmbientPolynomial) * p := by
  classical
  cases d with
  | zero =>
    have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous RealEight).mpr hd)
    rw [h0]
    simp [sphereCasimir, planeRotation]
  | succ d =>
    let T (i j : RealEight) := MvPolynomial.X i * MvPolynomial.pderiv j (planeRotation i j p)
    have hs (i j : RealEight) : planeRotation i j (planeRotation i j p) = T i j + T j i := by
      have hj : planeRotation j i p = -planeRotation i j p := by simp [planeRotation]
      change _ - _ = _ + MvPolynomial.X j * MvPolynomial.pderiv i (planeRotation j i p)
      rw [hj, map_neg, mul_neg, sub_eq_add_neg]
    have row (i : RealEight) :
        (∑ j : RealEight, T i j) = -((d : AmbientPolynomial) + 7) *
          (MvPolynomial.X i * MvPolynomial.pderiv i p) := by
      have hd' : (MvPolynomial.pderiv i p).IsHomogeneous d := hd.pderiv
      change (∑ j : RealEight, MvPolynomial.X i * MvPolynomial.pderiv j (planeRotation i j p)) = _
      rw [← Finset.mul_sum, sum_div_rotation, hh, hd'.sum_X_mul_pderiv, nsmul_eq_mul]
      ring
    have all : (∑ i : RealEight, ∑ j : RealEight, T i j) =
        -((d : AmbientPolynomial) + 7) * ((d+1 : ℕ) : AmbientPolynomial) * p := by
      simp_rw [row]
      rw [← Finset.mul_sum, hd.sum_X_mul_pderiv, nsmul_eq_mul]
      push_cast
      ring
    have both : (∑ i : RealEight, ∑ j : RealEight, planeRotation i j (planeRotation i j p)) =
        (∑ i : RealEight, ∑ j : RealEight, T i j) + (∑ i : RealEight, ∑ j : RealEight, T i j) := by
      simp_rw [hs, Finset.sum_add_distrib]
      exact congrArg (_ + ·) Finset.sum_comm
    rw [sphereCasimir, both, all]
    push_cast
    have half : (2 : AmbientPolynomial) * MvPolynomial.C (1/2 : ℂ) = 1 := by
      rw [← show MvPolynomial.C (2 : ℂ) = (2 : AmbientPolynomial) from map_ofNat _ _, ← map_mul]
      norm_num
    linear_combination ((d : AmbientPolynomial)+7)*((d : AmbientPolynomial)+1)*p * half

/-- The holomorphic degree-d boundary coordinate modes give explicit
    parent-sphere polynomial harmonics with Casimir d(d+6); the independent
    orbifold gauge selection in `coordinate_selection_rule` picks k|d. -/
theorem holomorphic_sphere_eigenvalue (d : ℕ) (p : Coordinates) (hd : p.IsHomogeneous d) :
    sphereCasimir (holomorphicLift p) = ((d * (d + 6) : ℕ) : AmbientPolynomial) * holomorphicLift p :=
  sphereCasimir_harmonic_homogeneous d _ (holomorphic_lift_harmonic p) (holomorphicLift_homogeneous hd)

/-- Evaluate the eight real coordinates as real scalars inside ℂ. -/
def realCoords (x : C4) (j : RealEight) : ℂ :=
  if j.1 then ((x j.2).im : ℂ) else ((x j.2).re : ℂ)

theorem eval_holomorphicLift_realCoords (x : C4) (p : Coordinates) :
    MvPolynomial.aeval (realCoords x) (holomorphicLift p) = (MvPolynomial.aeval x p : ℂ) := by
  change MvPolynomial.aeval (realCoords x) (MvPolynomial.aeval holVar p) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : C4 => MvPolynomial.aeval f p)
  funext i
  simp [holVar, realCoords]
  simpa only [mul_comm Complex.I] using Complex.re_add_im (x i)

/-- A homogeneous polynomial is determined by its restriction to the true round
    unit sphere in ℓ², including degree zero. Every point is on such a complex
    ray; no polynomial division or removal of the origin is used. -/
theorem transverse_ray (x : Gravity.Transverse) :
    ∃ (r : ℂ) (s : Gravity.SevenSphere), x = r • s.val := by
  by_cases hx : x = 0
  · let b := EuclideanSpace.basisFun (Fin 4) ℂ
    refine ⟨0,⟨b 0, Metric.mem_sphere.mpr ?_⟩,by simp [hx]⟩
    rw [dist_zero_right, b.norm_eq_one]
  · have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    refine ⟨(‖x‖ : ℂ),⟨(‖x‖⁻¹ : ℂ) • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩,?_⟩
    simp [smul_smul, hn]

section LensFunctions

local instance : MulAction Circle Gravity.SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : Gravity.Transverse) 1))

/-- Restriction and descent to the very same S⁷/μₖ used by the geometric
    flux/volume sector. This is a space of actual functions on the lens space. -/
def lensRestriction (k d : ℕ) : homogeneousInvariants k d →ₗ[ℂ] (Gravity.Lens k → ℂ) where
  toFun p := Quotient.lift (fun s : Gravity.SevenSphere => MvPolynomial.aeval (fun i => s.val i) p.val) (by
    rintro x y ⟨g,h⟩
    rw [← h]
    exact p.property.2 g (fun i => y.val i))
  map_add' := by
    intro p q
    funext z
    induction z using Quotient.inductionOn with | _ x =>
    change MvPolynomial.aeval _ (p.val + q.val) = _
    rw [map_add]
    rfl
  map_smul' := by
    intro c p
    funext z
    induction z using Quotient.inductionOn with | _ x =>
    change MvPolynomial.aeval _ (c • p.val) = _
    rw [map_smul]
    rfl

theorem lensRestriction_injective (k d : ℕ) : Function.Injective (lensRestriction k d) := by
  intro p q h
  apply Subtype.ext
  apply MvPolynomial.funext
  intro x
  obtain ⟨r,s,hs⟩ := transverse_ray (WithLp.toLp 2 x)
  have hx : x = r • (fun j => s.val j) :=
    congrArg (fun w : Gravity.Transverse => fun j => w j) hs
  have hp : p.val.IsHomogeneous d := p.property.1
  have hq : q.val.IsHomogeneous d := q.property.1
  have he := congrFun h (Quotient.mk _ s)
  change MvPolynomial.aeval (fun i => s.val i) p.val = MvPolynomial.aeval (fun i => s.val i) q.val at he
  change MvPolynomial.aeval x p.val = MvPolynomial.aeval x q.val
  rw [hx, hp.aeval_smul, hq.aeval_smul, he]

/-- Number of linearly independent degree-d holomorphic harmonic modes as
    functions on the actual round lens space. These are the maximal positive
    Hopf-charge components of the scalar harmonics, not the entire spectrum. -/
theorem lens_holomorphic_mode_count (k d : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (lensRestriction k d)) =
      if k ∣ d then (d + 3).choose 3 else 0 := by
  rw [LinearMap.finrank_range_of_inj (lensRestriction_injective k d),
    orbifold_holomorphic_hilbert_function]

end LensFunctions

/-! ### Linearized M2 metric–flux scalar tower

The input is the coupled scalar field equation, *not* either target mass.
Bastianelli–Zucchini, hep-th/9907047, eqs. (4), (11), for D=11, p=5 write
h for the internal metric trace and b for the dual six-form scalar. The AdS
d'Alembertian acts on the profile space; the angular Laplacian acts by
−d(d+6)/R². This does not implement the full eleven-dimensional action.
-/

def angularEigenvalue (d : ℕ) : ℝ := (d : ℝ) * (d+6)
def chiralMassL2 (d : ℕ) : ℝ := (d : ℝ) * ((d : ℝ)-6)/4
def heavyMassL2 (d : ℕ) : ℝ := ((d : ℝ)+6)*((d : ℝ)+12)/4

/-- Specialize the undiagonalized Freund–Rubin equations to a harmonic with
    eigenvalue d(d+6). Both the shifted chiral mass and the heavier scalar mass
    are conclusions. The exceptional d=0,1 sectors have separate gauge
    constraints, so the physical light tower starts at d=2. -/
theorem m2_metric_flux_decouple {V : Type*} [AddCommGroup V] [Module ℝ V]
    (boxA : V →ₗ[ℝ] V) (L R e : ℝ) (hL : 0 < L) (hR : R = 2 * L)
    (hflux : e^2 * R^2 = 18) (d : ℕ) (h b : V)
    (hh : boxA h = (angularEigenvalue d / R^2 + 4 * e^2) • h -
      ((28/3 : ℝ) * (angularEigenvalue d / R^2)) • b)
    (hb : boxA b = (angularEigenvalue d / R^2) • b - ((6/7 : ℝ)*e^2) • h) :
    L^2 • boxA (h + ((7/9 : ℝ)*((d : ℝ)+6)) • b) =
      chiralMassL2 d • (h + ((7/9 : ℝ)*((d : ℝ)+6)) • b) ∧
    L^2 • boxA (h - ((7/9 : ℝ)*(d : ℝ)) • b) =
      heavyMassL2 d • (h - ((7/9 : ℝ)*(d : ℝ)) • b) := by
  have hr : L^2 * (angularEigenvalue d / R^2) = angularEigenvalue d / 4 := by
    rw [hR]
    field_simp
    ring
  have he : L^2 * e^2 = 9/2 := by rw [hR] at hflux; nlinarith
  have hA : L^2 • boxA h = (angularEigenvalue d / 4 + 18) • h -
      ((7/3 : ℝ)*angularEigenvalue d) • b := by
    rw [hh, smul_sub, smul_smul, smul_smul]
    congr 2 <;> nlinarith only [hr, he]
  have hB : L^2 • boxA b = (angularEigenvalue d / 4) • b - (27/7 : ℝ) • h := by
    rw [hb, smul_sub, smul_smul, smul_smul, hr]
    congr 2 <;> nlinarith only [he]
  constructor
  · rw [map_add, map_smul, smul_add, smul_comm (L^2), hA, hB]
    dsimp only [angularEigenvalue, chiralMassL2]
    module
  · rw [map_sub, map_smul, smul_sub, smul_comm (L^2), hA, hB]
    dsimp only [angularEigenvalue, heavyMassL2]
    module

/-- Unshifted angular eigenvalue in AdS units, appropriate to a *minimally
    coupled massless probe*. It is not the mass of the metric–flux chiral mode. -/
theorem unshifted_probe_mass (L R : ℝ) (hL : 0 < L) (hR : R = 2*L) (d : ℕ) :
    L^2 * (angularEigenvalue d / R^2) = angularEigenvalue d / 4 ∧
    ((3 + (d : ℝ)/2) * ((3 + (d : ℝ)/2)-3) = angularEigenvalue d / 4) := by
  constructor
  · rw [hR]; field_simp; ring
  · unfold angularEigenvalue; ring

/-- Both possible AdS scalar indicial roots; supersymmetric shortening picks
    d/2 for this tower, rather than an indiscriminate choice of the upper root. -/
theorem chiral_indicial_roots (d : ℕ) (Δ : ℝ) :
    Δ*(Δ-3) = chiralMassL2 d ↔ Δ = (d : ℝ)/2 ∨ Δ = 3-(d : ℝ)/2 := by
  have h : Δ*(Δ-3)-chiralMassL2 d = (Δ-(d : ℝ)/2)*(Δ-(3-(d : ℝ)/2)) := by
    unfold chiralMassL2; ring
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For the shortening choice Δ=d/2: d=2 is alternate, d=3 is at the BF
    double root, and all d≥4 use the larger root. -/
theorem chiral_quantization_branches (d : ℕ) (hd : 2 ≤ d) :
    chiralMassL2 d + 9/4 = ((d : ℝ)-3)^2/4 ∧
    (d = 2 ↔ (d : ℝ)/2 < 3-(d : ℝ)/2) ∧
    (d = 3 ↔ (d : ℝ)/2 = 3-(d : ℝ)/2) ∧
    (4 ≤ d ↔ (d : ℝ)/2 > 3-(d : ℝ)/2) := by
  refine ⟨by unfold chiralMassL2; ring,?_,?_,?_⟩
  · constructor
    · rintro rfl; norm_num
    · intro h
      have hr : (d : ℝ) < 3 := by linarith
      have hn : d < 3 := by exact_mod_cast hr
      omega
  · constructor
    · rintro rfl; norm_num
    · intro h
      have hr : (d : ℝ) = 3 := by linarith
      exact_mod_cast hr
  · constructor
    · intro h
      have hr : (4 : ℝ) ≤ d := by exact_mod_cast h
      linarith
    · intro h
      have hr : 3 < (d : ℝ) := by linarith
      have hn : 3 < d := by exact_mod_cast hr
      omega

/-- Multiplicity of the holomorphic component in the lower *propagating*
    tower, excluding the constant and singleton. This labels linearized bulk
    harmonics (fixed d,k, large N), not multi-particle states or the dimension
    of a finite-N chiral ring. -/
def chiralModeMultiplicity (k d : ℕ) : ℕ :=
  if 2 ≤ d then Module.finrank ℂ (LinearMap.range (lensRestriction k d)) else 0

theorem projected_chiral_mode_multiplicity (k d : ℕ) [NeZero k] :
    chiralModeMultiplicity k d = if 2 ≤ d ∧ k ∣ d then (d+3).choose 3 else 0 := by
  by_cases h : 2 ≤ d <;> simp [chiralModeMultiplicity, h, lens_holomorphic_mode_count]

/-- This mixing is an invertible linear change of variables, not merely two
    convenient linear combinations of possibly dependent waves. Overall
    normalization of the eigenfields is immaterial to their wave equations. -/
def metricFluxEigenfieldEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] (d : ℕ) :
    (V × V) ≃ₗ[ℝ] (V × V) := by
  let a : ℝ := 7/9*((d:ℝ)+6)
  let c : ℝ := 7/9*(d:ℝ)
  have hn : a+c ≠ 0 := by dsimp [a,c]; positivity
  refine { toFun := fun x => (x.1 + a • x.2, x.1 - c • x.2)
           invFun := fun x => ((a+c)⁻¹ • (c • x.1 + a • x.2), (a+c)⁻¹ • (x.1-x.2))
           map_add' := ?_, map_smul' := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨h,b⟩ ⟨h',b'⟩
    apply Prod.ext <;> change _ = _ <;> dsimp <;> module
  · rintro r ⟨h,b⟩
    apply Prod.ext <;> change _ = _ <;> dsimp <;> module
  · rintro ⟨h,b⟩
    apply Prod.ext
    · change (a+c)⁻¹ • (c • (h+a•b) + a • (h-c•b)) = h
      rw [show c • (h+a•b) + a • (h-c•b) = (a+c) • h by module, ← mul_smul, inv_mul_cancel₀ hn, one_smul]
    · change (a+c)⁻¹ • ((h+a•b)-(h-c•b)) = b
      rw [show (h+a•b)-(h-c•b) = (a+c) • b by module, ← mul_smul, inv_mul_cancel₀ hn, one_smul]
  · rintro ⟨s,t⟩
    apply Prod.ext
    · change (a+c)⁻¹ • (c•s + a•t) + a • ((a+c)⁻¹ • (s-t)) = s
      rw [smul_comm a, ← smul_add, show c•s + a•t + a•(s-t) = (a+c) • s by module,
        ← mul_smul, inv_mul_cancel₀ hn,one_smul]
    · change (a+c)⁻¹ • (c•s + a•t) - c • ((a+c)⁻¹ • (s-t)) = t
      rw [smul_comm c, ← smul_sub, show c•s + a•t - c•(s-t) = (a+c) • t by module,
        ← mul_smul, inv_mul_cancel₀ hn,one_smul]

/-- Degree one has vanishing traceless spherical Hessian: the generic trace
    constraint must not be used. Instead, start with the one remaining equation
    of DeWolfe–Freedman–Gubser–Horowitz–Mitra, hep-th/0105047 (4.8), at p=4,
    q=7, R²□ᵧ=−7 and D=R²□ₓ. Exactly the combination π+(7/18)cb appears,
    with the *upper* mass 91/4 in AdS units. -/
theorem m2_degree_one_exception {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : V →ₗ[ℝ] V) (π cb : V)
    (eq : D π + ((19/7 : ℝ)*(-7)-72) • π -
      (1/18 : ℝ) • (D ((-7 : ℝ) • cb) + ((-7 : ℝ)-84) • ((-7 : ℝ) • cb)) = 0) :
    (1/4 : ℝ) • D (π+(7/18 : ℝ)•cb) = heavyMassL2 1 • (π+(7/18 : ℝ)•cb) := by
  have fact : D π + ((19/7 : ℝ)*(-7)-72) • π -
      (1/18 : ℝ) • (D ((-7 : ℝ) • cb) + ((-7 : ℝ)-84) • ((-7 : ℝ) • cb)) =
        D (π+(7/18 : ℝ)•cb) - (91 : ℝ) • (π+(7/18 : ℝ)•cb) := by
    rw [map_add,map_smul,map_smul]; module
  rw [fact,sub_eq_zero] at eq
  rw [eq,smul_smul]
  norm_num [heavyMassL2]

/-- The low-mode equation only sees one equivalence class of amplitudes. This
    is the null direction of the *reduced scalar equation*, not an independent
    construction of its eleven-dimensional gauge transformations. -/
theorem degree_one_scalar_fiber {V : Type*} [AddCommGroup V] [Module ℝ V] (p b p' b' : V) :
    p + (7/18 : ℝ) • b = p' + (7/18 : ℝ) • b' ↔
    ∃ u : V, p' = p + (7/18 : ℝ) • u ∧ b' = b-u := by
  constructor
  · intro h
    refine ⟨b-b', ?_, by abel⟩
    rw [smul_sub]
    calc
      p' = (p' + (7/18 : ℝ) • b') - (7/18 : ℝ) • b' := by abel
      _ = (p + (7/18 : ℝ) • b) - (7/18 : ℝ) • b' := by rw [h]
      _ = _ := by abel
  · rintro ⟨u,rfl,rfl⟩
    module

/-- For the constant spherical harmonic the flux potential is differentiated
    on the sphere and has no scalar amplitude. The sole surviving trace/breathing
    equation (4.10) has m²L²=18; no degree-zero massless chiral bulk scalar. -/
theorem m2_degree_zero_breathing {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : V →ₗ[ℝ] V) (π : V) (h : D π = (2*(7-1:ℝ)^2) • π) :
    (1/4 : ℝ) • D π = heavyMassL2 0 • π := by
  rw [h,smul_smul]
  norm_num [heavyMassL2]

/-! ### One-particle additive observables versus finite-N products -/

/-- Free additive extension to arbitrary finite unordered configurations:
    a single-particle observable is summed independently over branes.
    Conversely, *every* observable additive under disjoint union arises
    uniquely from its value on a single brane. -/
def oneBodyPrimitiveEquiv (X : Type*) : (X → ℂ) ≃ₗ[ℂ] (Multiset X →+ ℂ) where
  toFun f := { toFun := fun s => (s.map f).sum
               map_zero' := by simp, map_add' := by intro x y; simp }
  invFun F x := F {x}
  left_inv f := by
    funext x
    change (({x} : Multiset X).map f).sum = f x
    simp
  right_inv F := by
    ext x
    change (({x} : Multiset X).map (fun a => F {a})).sum = F {x}
    simp
  map_add' f g := by
    ext x
    change (({x} : Multiset X).map (f+g)).sum = (({x} : Multiset X).map f).sum + (({x} : Multiset X).map g).sum
    simp
  map_smul' r f := by
    ext x
    change (({x} : Multiset X).map (r•f)).sum = r • (({x} : Multiset X).map f).sum
    simp

/-- The one-body trace at fixed brane number, on the actual symmetric product;
    not the full polynomial/algebra space on that product. -/
def finiteOneBodyTrace (X : Type*) (n : ℕ) : (X → ℂ) →ₗ[ℂ] (Sym X n → ℂ) :=
  { toFun := fun f z => (z.val.map f).sum
    map_add' := by
      intro f g
      funext z
      exact congrArg (fun F : Multiset X →+ ℂ => F z.val) ((oneBodyPrimitiveEquiv X).map_add f g)
    map_smul' := by
      intro r f
      funext z
      exact congrArg (fun F : Multiset X →+ ℂ => F z.val) ((oneBodyPrimitiveEquiv X).map_smul r f) }

@[simp] theorem finiteOneBodyTrace_apply {X : Type*} (n : ℕ) (f : X → ℂ) (z : Sym X n) :
    finiteOneBodyTrace X n f z = (z.val.map f).sum := rfl

theorem finiteOneBodyTrace_injective (X : Type*) (n : ℕ) (hn : 0 < n) :
    Function.Injective (finiteOneBodyTrace X n) := by
  intro f g h
  funext x
  have hp := congrFun h (Sym.replicate n x)
  change ((Multiset.replicate n x).map f).sum = ((Multiset.replicate n x).map g).sum at hp
  simpa [nsmul_eq_mul, Nat.ne_of_gt hn] using hp

/-- Evaluation on the rank-one moduli cone, used to define its additive
    extension rather than postulating a space of traces. -/
def coneEvaluation (k d : ℕ) : homogeneousInvariants k d →ₗ[ℂ] (Orbifold k → ℂ) where
  toFun p := Quotient.lift (fun x : C4 => MvPolynomial.aeval x p.val) (by
    rintro x y ⟨g,h⟩; rw [← h]; exact p.property.2 g y)
  map_add' := by
    intro p q; funext z; induction z using Quotient.inductionOn with | _ x =>
    change MvPolynomial.aeval x (p.val + q.val) = _; rw [map_add]; rfl
  map_smul' := by
    intro r p; funext z; induction z using Quotient.inductionOn with | _ x =>
    change MvPolynomial.aeval x (r • p.val) = _; rw [map_smul]; rfl

theorem coneEvaluation_injective (k d : ℕ) : Function.Injective (coneEvaluation k d) := by
  intro p q h
  exact Subtype.ext (MvPolynomial.funext fun x => congrFun h (Quotient.mk _ x))

/-- Restricting the stable additive family to Symⁿ preserves exactly its
    degree-d dimension for every n>0, by evaluating on n coincident points.
    This is *linear* independence; finite-N traces can obey product relations. -/
theorem finiteN_additive_holomorphic_count (k d n : ℕ) [NeZero k] (hn : 0 < n) :
    Module.finrank ℂ (LinearMap.range ((finiteOneBodyTrace (Orbifold k) n).comp (coneEvaluation k d))) =
      if k ∣ d then (d+3).choose 3 else 0 := by
  have hi : Function.Injective ((finiteOneBodyTrace (Orbifold k) n).comp (coneEvaluation k d)) :=
    fun _ _ h => (coneEvaluation_injective k d) ((finiteOneBodyTrace_injective (Orbifold k) n hn) h)
  rw [LinearMap.finrank_range_of_inj hi]
  exact orbifold_holomorphic_hilbert_function k d

/-- Concrete warning against treating the stable one-body tower as a set of
    algebraically independent finite-N generators. For *any* observable f on
    *any* unordered two-brane configuration: 2p₃ = 3p₁p₂−p₁³. -/
theorem two_brane_trace_identity {X : Type*} (f : X → ℂ) (z : Sym X 2) :
    2 * finiteOneBodyTrace X 2 (fun x => f x ^ 3) z =
      3 * finiteOneBodyTrace X 2 f z * finiteOneBodyTrace X 2 (fun x => f x ^ 2) z -
        (finiteOneBodyTrace X 2 f z)^3 := by
  obtain ⟨v,hv⟩ := forgetOrdering_surjective X 2 z
  change forgetOrdering v = z at hv
  rw [← hv]
  change 2 * ((Finset.univ.val.map v).map (fun x => f x ^ 3)).sum = _
  simp [finiteOneBodyTrace, oneBodyPrimitiveEquiv, forgetOrdering, Fin.univ_val_map,
    List.ofFn_succ, List.ofFn_zero]
  ring

/-! ### Mixed holomorphic/antiholomorphic harmonic components -/

abbrev MixedIndex := Sum (Fin 4) (Fin 4)
abbrev MixedPolynomial := MvPolynomial MixedIndex ℂ
def biWeight : MixedIndex → ℕ × ℕ := Sum.elim (fun _ => (1,0)) (fun _ => (0,1))
def biSpace (a b : ℕ) := MvPolynomial.weightedHomogeneousSubmodule ℂ biWeight (a,b)
abbrev splitExponent := (Finsupp.sumFinsuppAddEquivProdFinsupp :
  (MixedIndex →₀ ℕ) ≃+ ((Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ)))

theorem biWeight_eq (u : MixedIndex →₀ ℕ) :
    Finsupp.weight biWeight u = ((splitExponent u).1.degree,(splitExponent u).2.degree) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type]
  apply Prod.ext <;> simp [biWeight, Finsupp.degree_eq_sum, splitExponent, Prod.fst_sum, Prod.snd_sum,
    Finsupp.fst_sumFinsuppAddEquivProdFinsupp, Finsupp.snd_sumFinsuppAddEquivProdFinsupp]

theorem biform_homogeneous {a b : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace a b) :
    p.IsHomogeneous (a+b) := by
  intro u hu
  have he := h hu
  rw [biWeight_eq] at he
  change ((splitExponent u).1.degree,(splitExponent u).2.degree) = (a,b) at he
  change Finsupp.weight (fun _ : MixedIndex => (1 : ℕ)) u = _
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simpa [Finsupp.degree_eq_sum, splitExponent] using congrArg₂ (·+·) h₁ h₂

def biExponentEquiv (a b : ℕ) :
    {u : MixedIndex →₀ ℕ // Finsupp.weight biWeight u = (a,b)} ≃ Sym (Fin 4) a × Sym (Fin 4) b := by
  let A := Sym.equivNatSum (Fin 4) a
  let B := Sym.equivNatSum (Fin 4) b
  refine { toFun := fun u => (A.symm ⟨(splitExponent u.val).1,?_⟩, B.symm ⟨(splitExponent u.val).2,?_⟩)
           invFun := fun s => ⟨splitExponent.symm ((A s.1).val,(B s.2).val),?_⟩
           left_inv := ?_, right_inv := ?_ }
  · exact congrArg Prod.fst ((biWeight_eq u.val).symm.trans u.property)
  · exact congrArg Prod.snd ((biWeight_eq u.val).symm.trans u.property)
  · rw [biWeight_eq, AddEquiv.apply_symm_apply]
    exact Prod.ext (A s.1).property (B s.2).property
  · intro u
    apply Subtype.ext
    simp
  · rintro ⟨x,y⟩
    apply Prod.ext <;> simp

noncomputable instance biSpace_finite (a b : ℕ) : Module.Finite ℂ (biSpace a b) := by
  classical
  let S := {u : MixedIndex →₀ ℕ | Finsupp.weight biWeight u = (a,b)}
  letI : Fintype S := Fintype.ofEquiv _ (biExponentEquiv a b).symm
  unfold biSpace
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℂ S)

theorem biform_dimension (a b : ℕ) :
    Module.finrank ℂ (biSpace a b) = (a+3).choose 3 * (b+3).choose 3 := by
  classical
  let S := {u : MixedIndex →₀ ℕ | Finsupp.weight biWeight u = (a,b)}
  letI : Fintype S := Fintype.ofEquiv _ (biExponentEquiv a b).symm
  unfold biSpace
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank ℂ (MvPolynomial.restrictSupport ℂ S) = _
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ S),
    Fintype.card_congr (show S ≃ Sym (Fin 4) a × Sym (Fin 4) b from biExponentEquiv a b), Fintype.card_prod]
  have h (d : ℕ) : Fintype.card (Sym (Fin 4) d) = (d+3).choose 3 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin, show 4+d-1=d+3 by omega]
    simpa using (Nat.choose_symm (n := d+3) (k := d) (by omega)).symm
  rw [h,h]

/-- Complex radial trace factor Σ zᵢwᵢ, with wᵢ representing z̄ᵢ. -/
def mixedRadius : MixedPolynomial :=
  ∑ i : Fin 4, MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i)

/-- The actual holomorphic-antiholomorphic trace operator Σ ∂zᵢ∂wᵢ. The
    eight-real-variable Laplacian uses four times this normalization. -/
def mixedTrace : MixedPolynomial →ₗ[ℂ] MixedPolynomial :=
  ∑ i : Fin 4, (MvPolynomial.pderiv (.inl i)).toLinearMap.comp (MvPolynomial.pderiv (.inr i)).toLinearMap

theorem mixedTrace_apply (p : MixedPolynomial) :
    mixedTrace p = ∑ i : Fin 4, MvPolynomial.pderiv (.inl i) (MvPolynomial.pderiv (.inr i) p) := by
  simp [mixedTrace, LinearMap.sum_apply]

theorem pderiv_mixedRadius (i : Fin 4) :
    MvPolynomial.pderiv (.inl i) mixedRadius = MvPolynomial.X (.inr i) ∧
    MvPolynomial.pderiv (.inr i) mixedRadius = MvPolynomial.X (.inl i) := by
  constructor <;> simp [mixedRadius, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq]

/-- Fischer's commutator in four complex coordinates. The trace of r²p is
    r² times the trace plus (a+b+4)p; the numerical curvature/trace shift is
    proved from the differential operators and Euler's identity. -/
theorem biform_fischer_commutator {a b : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace a b) :
    mixedTrace (mixedRadius*p) = mixedRadius*mixedTrace p + ((a+b+4 : ℕ) : MixedPolynomial)*p := by
  have hi (i : Fin 4) : MvPolynomial.pderiv (.inl i) (MvPolynomial.pderiv (.inr i) (mixedRadius*p)) =
      p + MvPolynomial.X (.inl i) * MvPolynomial.pderiv (.inl i) p +
      MvPolynomial.X (.inr i) * MvPolynomial.pderiv (.inr i) p +
      mixedRadius * MvPolynomial.pderiv (.inl i) (MvPolynomial.pderiv (.inr i) p) := by
    simp only [MvPolynomial.pderiv_mul, (pderiv_mixedRadius i).1, (pderiv_mixedRadius i).2,
      map_add, MvPolynomial.pderiv_X_self, one_mul, add_assoc]
  have euler := (biform_homogeneous h).sum_X_mul_pderiv
  rw [Fintype.sum_sum_type] at euler
  rw [mixedTrace_apply, mixedTrace_apply]
  simp_rw [hi, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  rw [show (∑ _ : Fin 4, p) = 4 • p by simp]
  rw [nsmul_eq_mul] at euler
  push_cast at euler
  push_cast
  rw [nsmul_eq_mul]
  push_cast
  linear_combination euler

theorem mixedRadius_mem : mixedRadius ∈ biSpace 1 1 := by
  apply (biSpace 1 1).sum_mem
  intro i _
  exact (MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inl i)).mul
    (MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inr i))

theorem mixed_raise_mem {a b : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace a b) :
    mixedRadius*p ∈ biSpace (a+1) (b+1) := by
  have hR : mixedRadius.IsWeightedHomogeneous biWeight (1,1) := mixedRadius_mem
  have hP : p.IsWeightedHomogeneous biWeight (a,b) := h
  simpa [biSpace, MvPolynomial.mem_weightedHomogeneousSubmodule, add_comm] using hR.mul hP

theorem mixed_lower_mem {a b : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace (a+1) (b+1)) :
    mixedTrace p ∈ biSpace a b := by
  rw [mixedTrace_apply]
  apply (biSpace a b).sum_mem
  intro i _
  have hP : p.IsWeightedHomogeneous biWeight (a+1,b+1) := h
  have hw : (MvPolynomial.pderiv (.inr i) p).IsWeightedHomogeneous biWeight (a+1,b) :=
    hP.pderiv (by simp [biWeight])
  exact hw.pderiv (by simp [biWeight])

/-- Pure holomorphic or pure antiholomorphic degree has no traces. -/
theorem mixed_axis_trace_zero {a b : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace a b)
    (zeroDegree : a = 0 ∨ b = 0) : mixedTrace p = 0 := by
  classical
  rw [mixedTrace_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply MvPolynomial.ext
  intro u
  simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
  have hz : p.coeff ((u+Finsupp.single (.inl i) 1)+Finsupp.single (.inr i) 1) = 0 := by
    by_contra hn
    have he := h hn
    simp only [map_add, Finsupp.weight_single, one_smul] at he
    rcases zeroDegree with rfl | rfl
    · have hf := congrArg Prod.fst he
      change ((Finsupp.weight biWeight u).1 + 1) + 0 = 0 at hf
      omega
    · have hf := congrArg Prod.snd he
      change ((Finsupp.weight biWeight u).2 + 0) + 1 = 0 at hf
      omega
  simp [hz]

/-- Positivity without appealing to any analytic realization of the Fischer
    pairing. Commuting the lowering operator through the radial raising
    operator increases the shift; induction ends at the traceless axes. -/
theorem biform_fischer_injective (a b j : ℕ) (p : MixedPolynomial) (h : p ∈ biSpace a b)
    (hz : mixedTrace (mixedRadius*p) + j • p = 0) : p = 0 := by
  induction a generalizing b j p with
  | zero =>
    rw [biform_fischer_commutator h, mixed_axis_trace_zero h (Or.inl rfl), mul_zero, zero_add,
      nsmul_eq_mul, ← add_mul] at hz
    apply (mul_eq_zero.mp hz).resolve_left
    norm_cast
    omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [biform_fischer_commutator h, mixed_axis_trace_zero h (Or.inr rfl), mul_zero, zero_add,
        nsmul_eq_mul, ← add_mul] at hz
      apply (mul_eq_zero.mp hz).resolve_left
      norm_cast
      omega
    | succ b =>
      let q := mixedTrace p
      let m := (a+1)+(b+1)+4
      have hm : mixedRadius*q + (m+j) • p = 0 := by
        rw [biform_fischer_commutator h, ← nsmul_eq_mul] at hz
        simpa only [m, q, add_nsmul, add_assoc] using hz
      have hn : mixedTrace (mixedRadius*q) + (m+j) • q = 0 := by
        simpa only [map_add, map_nsmul, map_zero, q] using congrArg mixedTrace hm
      have hq : q = 0 := ih b (m+j) q (mixed_lower_mem h) hn
      rw [hq,mul_zero,zero_add,nsmul_eq_mul] at hm
      apply (mul_eq_zero.mp hm).resolve_left
      dsimp [m]
      positivity

def mixedRaise (a b : ℕ) : biSpace a b →ₗ[ℂ] biSpace (a+1) (b+1) :=
  ((LinearMap.mulLeft ℂ mixedRadius).comp (biSpace a b).subtype).codRestrict _
    (fun p => mixed_raise_mem p.property)

def mixedLower (a b : ℕ) : biSpace (a+1) (b+1) →ₗ[ℂ] biSpace a b :=
  (mixedTrace.comp (biSpace (a+1) (b+1)).subtype).codRestrict _ (fun p => mixed_lower_mem p.property)

/-- The trace contraction onto the preceding bidegree is surjective; a count
    obtained by formal subtraction alone would not justify this. -/
theorem mixedTrace_surjective (a b : ℕ) : Function.Surjective (mixedLower a b) := by
  let F := (mixedLower a b).comp (mixedRaise a b)
  have hi : Function.Injective F := by
    intro x y h
    apply sub_eq_zero.mp
    apply Subtype.ext
    have hh : F (x-y) = 0 := by rw [map_sub,h,sub_self]
    apply biform_fischer_injective a b 0 (x-y).val (x-y).property
    rw [zero_nsmul,add_zero]
    have hs := congrArg Subtype.val hh
    change mixedTrace (mixedRadius * (x-y).val) = 0 at hs
    exact hs
  have hs : Function.Surjective F := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hi
  exact fun y => by obtain ⟨x,hx⟩ := hs y; exact ⟨mixedRaise a b x,hx⟩

/-- Actual kernel dimension, including trace subtraction, at bidegree
    (a+1,b+1). The two pure axes have no traces. -/
theorem mixed_harmonic_dimension (a b : ℕ) :
    Module.finrank ℂ (LinearMap.ker (mixedLower a b)) =
      (a+4).choose 3 * (b+4).choose 3 - (a+3).choose 3 * (b+3).choose 3 := by
  have h := (mixedLower a b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (mixedTrace_surjective a b), finrank_top, biform_dimension,
    biform_dimension] at h
  simp only [Nat.add_assoc, show 1+3=4 from rfl] at h
  exact Nat.eq_sub_of_add_eq (by rw [Nat.add_comm]; exact h)

def antiVar (j : Fin 4) : AmbientPolynomial :=
  MvPolynomial.X (false,j) - MvPolynomial.C Complex.I * MvPolynomial.X (true,j)

def mixedLift : MixedPolynomial →ₐ[ℂ] AmbientPolynomial := MvPolynomial.aeval (Sum.elim holVar antiVar)

def mixedUnlift : AmbientPolynomial →ₐ[ℂ] MixedPolynomial := MvPolynomial.aeval (fun u =>
  if u.1 then (-Complex.I/2) • (MvPolynomial.X (.inl u.2) - MvPolynomial.X (.inr u.2))
  else (1/2 : ℂ) • (MvPolynomial.X (.inl u.2) + MvPolynomial.X (.inr u.2)))

theorem mixedLift_injective : Function.Injective mixedLift := by
  have hi : Complex.I * (-Complex.I/2) = 1/2 := by
    rw [mul_div_assoc',mul_neg,Complex.I_mul_I, neg_neg]
  have hc : mixedUnlift.comp mixedLift = AlgHom.id ℂ MixedPolynomial := by
    apply MvPolynomial.algHom_ext
    intro q
    cases q with
    | inl i =>
      simp only [AlgHom.comp_apply, mixedLift, MvPolynomial.aeval_X, Sum.elim_inl, holVar,
        ← MvPolynomial.smul_eq_C_mul, map_add, map_smul, mixedUnlift, Bool.false_eq_true,
        ite_false, ite_true, smul_smul, hi, AlgHom.id_apply]
      module
    | inr i =>
      simp only [AlgHom.comp_apply, mixedLift, MvPolynomial.aeval_X, Sum.elim_inr, antiVar,
        ← MvPolynomial.smul_eq_C_mul, map_sub, map_smul, mixedUnlift, Bool.false_eq_true,
        ite_false, ite_true, smul_smul, hi, AlgHom.id_apply]
      module
  exact Function.LeftInverse.injective (show Function.LeftInverse mixedUnlift mixedLift from
    fun p => DFunLike.congr_fun hc p)

def mixedEval (x : C4) (p : MixedPolynomial) : ℂ :=
  MvPolynomial.eval (Sum.elim x (fun i => star (x i))) p

theorem eval_mixedLift_realCoords (x : C4) (p : MixedPolynomial) :
    MvPolynomial.eval (realCoords x) (mixedLift p) = mixedEval x p := by
  change MvPolynomial.aeval (realCoords x) (MvPolynomial.aeval _ p) = MvPolynomial.aeval _ p
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : MixedIndex → ℂ => MvPolynomial.aeval f p)
  funext q
  cases q with
  | inl i =>
    change MvPolynomial.aeval _ (holVar i) = x i
    simp [holVar, realCoords]
    simpa only [mul_comm Complex.I] using Complex.re_add_im (x i)
  | inr i =>
    change MvPolynomial.aeval _ (antiVar i) = star (x i)
    simp [antiVar, realCoords]
    apply Complex.ext <;> simp

/-- A formal polynomial in z and w is determined by its evaluations at
    w=conj z. This uses infinite-field extensionality on the real locus of C⁸,
    not a false assumption that z and its conjugate vary independently. -/
theorem mixedEval_injective : Function.Injective (fun p : MixedPolynomial => fun x : C4 => mixedEval x p) := by
  intro p q h
  apply mixedLift_injective
  apply MvPolynomial.funext_set (fun _ : RealEight => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro y hy
  have hr (i : RealEight) : ∃ r : ℝ, (r : ℂ) = y i := hy i (Set.mem_univ _)
  choose f hf using hr
  let x : C4 := fun i => ⟨f (false,i), f (true,i)⟩
  have he : y = realCoords x := by
    funext i
    rcases i with ⟨b,i⟩
    cases b <;> simp [realCoords,x,hf]
  rw [he, eval_mixedLift_realCoords, eval_mixedLift_realCoords]
  exact congrFun h x

theorem mixed_bigrade_scaling {a b : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace a b)
    (c t : ℂ) (x : MixedIndex → ℂ) :
    MvPolynomial.eval (fun i => Sum.elim (fun _ => c) (fun _ => t) i * x i) p =
      (c^a * t^b) * MvPolynomial.eval x p := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hb := h (MvPolynomial.mem_support_iff.mp hu)
  rw [biWeight_eq] at hb
  have hu₁ : (∑ i : Fin 4, u (.inl i)) = a := by
    simpa [Finsupp.degree_eq_sum,splitExponent] using congrArg Prod.fst hb
  have hu₂ : (∑ i : Fin 4, u (.inr i)) = b := by
    simpa [Finsupp.degree_eq_sum,splitExponent] using congrArg Prod.snd hb
  simp only [mul_pow,Finset.prod_mul_distrib]
  rw [Fintype.prod_sum_type (fun i => (Sum.elim (fun _ => c) (fun _ => t) i)^(u i))]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_pow_eq_pow_sum, hu₁, hu₂]
  ring

/-- The Hopf phase on the actual real locus acts with integer charge a−b. -/
theorem mixed_hopf_transform {a b : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace a b)
    (g : Circle) (x : C4) :
    mixedEval (g • x) p = (g : ℂ)^((a : ℤ)-b) * mixedEval x p := by
  have he : (Sum.elim (g • x) (fun i => star ((g • x) i)) : MixedIndex → ℂ) =
      fun i => Sum.elim (fun _ => (g:ℂ)) (fun _ => (g:ℂ)⁻¹) i *
        Sum.elim x (fun j => star (x j)) i := by
    funext i
    cases i with
    | inl j => rfl
    | inr j =>
      change star ((g : ℂ)*x j) = (g : ℂ)⁻¹ * star (x j)
      rw [star_mul, ← show ((g⁻¹ : Circle):ℂ) = star (g:ℂ) from Circle.coe_inv_eq_conj g,
        Circle.coe_inv, mul_comm]
  rw [mixedEval, he, mixed_bigrade_scaling h, zpow_sub₀ (Circle.coe_ne_zero g),
    zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  rfl

theorem residual_int_character_iff (k : ℕ) [NeZero k] (q : ℤ) :
    (∀ g : residual k, ((g : Circle) : ℂ)^q = 1) ↔ (k : ℤ) ∣ q := by
  constructor
  · intro h
    have hh : residualGenerator k ^ q = 1 := by
      apply Subtype.ext; apply Circle.ext; simpa using h (residualGenerator k)
    rw [residualGenerator, ← map_zpow, ← (cyclicResidualEquiv k).map_one,
      (cyclicResidualEquiv k).injective.eq_iff] at hh
    change q • (1 : ZMod k) = 0 at hh
    simpa only [zsmul_eq_mul,mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd] using hh
  · rintro ⟨m,rfl⟩ g
    have hg : ((g : Circle) : ℂ)^k = 1 := by
      simpa using congrArg (fun z : Circle => (z:ℂ)) g.property
    rw [zpow_mul, zpow_natCast, hg, one_zpow]


theorem antiVar_pderiv (b : Bool) (i j : Fin 4) :
    MvPolynomial.pderiv (b,i) (antiVar j) =
      if j = i then MvPolynomial.C (if b then -Complex.I else 1) else 0 := by
  classical
  cases b <;> by_cases h : j = i <;> simp [antiVar, MvPolynomial.pderiv_X, h, Ne.symm]

theorem mixedLift_deriv_real (i : Fin 4) (p : MixedPolynomial) :
    MvPolynomial.pderiv (false,i) (mixedLift p) =
      mixedLift (MvPolynomial.pderiv (Sum.inl (β := Fin 4) i) p) + mixedLift (MvPolynomial.pderiv (Sum.inr (α := Fin 4) i) p) := by
  rw [mixedLift, pderiv_aeval_rule, Fintype.sum_sum_type]
  simp [holVar_pderiv,antiVar_pderiv,jacobianFactor,ite_mul,mixedLift]

theorem mixedLift_deriv_imag (i : Fin 4) (p : MixedPolynomial) :
    MvPolynomial.pderiv (true,i) (mixedLift p) =
      MvPolynomial.C Complex.I * (mixedLift (MvPolynomial.pderiv (Sum.inl (β := Fin 4) i) p) -
        mixedLift (MvPolynomial.pderiv (Sum.inr (α := Fin 4) i) p)) := by
  rw [mixedLift, pderiv_aeval_rule, Fintype.sum_sum_type]
  simp [holVar_pderiv,antiVar_pderiv,jacobianFactor,ite_mul,mixedLift]
  ring

/-- Wirtinger trace = 1/4 of the genuine ambient eight-coordinate Laplacian.
    Neither harmonicity nor the normalization factor is a hypothesis. -/
theorem mixed_laplacian_intertwines (p : MixedPolynomial) :
    flatLaplacian (mixedLift p) = 4 * mixedLift (mixedTrace p) := by
  have h (i : Fin 4) :
      MvPolynomial.pderiv (true,i) (MvPolynomial.pderiv (true,i) (mixedLift p)) +
      MvPolynomial.pderiv (false,i) (MvPolynomial.pderiv (false,i) (mixedLift p)) =
      4 * mixedLift (MvPolynomial.pderiv (Sum.inl (β := Fin 4) i) (MvPolynomial.pderiv (Sum.inr (α := Fin 4) i) p)) := by
    simp only [mixedLift_deriv_real, mixedLift_deriv_imag, MvPolynomial.pderiv_C_mul, map_add, map_sub]
    have hI : (MvPolynomial.C Complex.I : AmbientPolynomial) * MvPolynomial.C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I]; simp
    rw [MvPolynomial.pderiv_comm (Sum.inr (α := Fin 4) i) (Sum.inl (β := Fin 4) i)]
    linear_combination (-mixedLift (MvPolynomial.pderiv (Sum.inl (β := Fin 4) i) (MvPolynomial.pderiv (Sum.inl (β := Fin 4) i) p))
      + 2*mixedLift (MvPolynomial.pderiv (Sum.inl (β := Fin 4) i) (MvPolynomial.pderiv (Sum.inr (α := Fin 4) i) p))
      - mixedLift (MvPolynomial.pderiv (Sum.inr (α := Fin 4) i) (MvPolynomial.pderiv (Sum.inr (α := Fin 4) i) p))) * (-hI)
  rw [flatLaplacian, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
    mixedTrace_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem mixedLift_homogeneous {a b : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace a b) :
    (mixedLift p).IsHomogeneous (a+b) := by
  have hv (t : MixedIndex) : ((Sum.elim holVar antiVar) t).IsHomogeneous 1 := by
    cases t with
    | inl i =>
      exact (MvPolynomial.isHomogeneous_X ℂ (false,i)).add ((MvPolynomial.isHomogeneous_X ℂ (true,i)).C_mul _)
    | inr i =>
      exact (MvPolynomial.isHomogeneous_X ℂ (false,i)).sub ((MvPolynomial.isHomogeneous_X ℂ (true,i)).C_mul _)
  simpa [mixedLift] using (biform_homogeneous h).aeval _ hv

/-- Traceless biforms of *arbitrary* bidegree realized as actual parent-sphere
    scalar harmonic polynomials of total degree a+b and Casimir (a+b)(a+b+6). -/
theorem mixed_sphere_harmonic {a b : ℕ} {p : MixedPolynomial}
    (h : p ∈ biSpace a b) (hT : mixedTrace p = 0) :
    flatLaplacian (mixedLift p) = 0 ∧
    sphereCasimir (mixedLift p) = (((a+b)*(a+b+6) : ℕ) : AmbientPolynomial) * mixedLift p := by
  have hz : flatLaplacian (mixedLift p) = 0 := by rw [mixed_laplacian_intertwines,hT,map_zero,mul_zero]
  exact ⟨hz,sphereCasimir_harmonic_homogeneous (a+b) _ hz (mixedLift_homogeneous h)⟩

def harmonicBiforms (a b : ℕ) : Submodule ℂ (biSpace a b) :=
  LinearMap.ker (mixedTrace.comp (biSpace a b).subtype)

theorem harmonic_bidegree_dimension (a b : ℕ) :
    Module.finrank ℂ (harmonicBiforms a b) =
      (a+3).choose 3 * (b+3).choose 3 - (a+2).choose 3 * (b+2).choose 3 := by
  by_cases h : a=0 ∨ b=0
  · have he : harmonicBiforms a b = ⊤ := by
      apply top_unique
      exact fun p _ => mixed_axis_trace_zero p.property h
    have hh := congrArg (fun S : Submodule ℂ (biSpace a b) => Module.finrank ℂ S) he
    rw [finrank_top, biform_dimension] at hh
    rcases h with rfl | rfl <;> simpa using hh
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun e => h (Or.inl e))
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun e => h (Or.inr e))
    have he : harmonicBiforms (a+1) (b+1) = LinearMap.ker (mixedLower a b) := by
      ext p
      change mixedTrace p.val = 0 ↔ (mixedLower a b) p = 0
      exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    have hh := congrArg (fun S : Submodule ℂ (biSpace (a+1) (b+1)) => Module.finrank ℂ S) he
    exact hh.trans (mixed_harmonic_dimension a b)

theorem mixedEval_smul {a b : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace a b) (r : ℂ) (x : C4) :
    mixedEval (r • x) p = (r^a * (star r)^b) * mixedEval x p := by
  have he : (Sum.elim (r • x) (fun j => star ((r • x) j)) : MixedIndex → ℂ) =
      fun i => Sum.elim (fun _ => r) (fun _ => star r) i * Sum.elim x (fun j => star (x j)) i := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => change star (r*x j) = star r * star (x j); rw [star_mul,mul_comm]
  rw [mixedEval, he, mixed_bigrade_scaling h]; rfl

/-- Residual invariance is defined by evaluating the actual polynomials on
    rotated complex four-vectors; the integer charge selection is a theorem. -/
def invariantBiforms (k a b : ℕ) : Submodule ℂ (harmonicBiforms a b) where
  carrier := {p | ∀ (g : residual k) (x : C4), mixedEval (g • x) p.val.val = mixedEval x p.val.val}
  zero_mem' := by simp [mixedEval]
  add_mem' := by
    intro p q hp hq g x
    change MvPolynomial.eval _ (p.val.val+q.val.val) = MvPolynomial.eval _ (p.val.val+q.val.val)
    simp only [map_add]
    exact congrArg₂ (·+·) (hp g x) (hq g x)
  smul_mem' := by
    intro r p hp g x
    change MvPolynomial.aeval _ (r • p.val.val) = (MvPolynomial.aeval _ (r • p.val.val) : ℂ)
    rw [map_smul,map_smul]
    exact congrArg (r • ·) (hp g x)

theorem mixed_orbifold_sector (k a b : ℕ) [NeZero k] :
    invariantBiforms k a b = if (k : ℤ) ∣ ((a : ℤ)-b) then ⊤ else ⊥ := by
  by_cases h : (k : ℤ) ∣ ((a : ℤ)-b)
  · rw [if_pos h]; apply top_unique
    intro p _ g x
    change mixedEval ((g : Circle) • x) p.val.val = mixedEval x p.val.val
    rw [mixed_hopf_transform p.val.property, (residual_int_character_iff k _).2 h g, one_mul]
  · rw [if_neg h]
    refine le_antisymm (fun p hp => ?_) bot_le
    change p = 0
    apply Subtype.ext; apply Subtype.ext; apply mixedEval_injective
    have h' : ¬∀ g : residual k, ((g : Circle) : ℂ)^((a : ℤ)-b) = 1 :=
      fun q => h ((residual_int_character_iff k _).1 q)
    push_neg at h'
    obtain ⟨g,hg⟩ := h'
    funext x
    have eq := hp g x
    change mixedEval ((g : Circle) • x) p.val.val = mixedEval x p.val.val at eq
    rw [mixed_hopf_transform p.val.property] at eq
    change mixedEval x p.val.val = MvPolynomial.eval _ 0
    rw [map_zero]
    exact (mul_eq_zero.mp (show (((g : Circle):ℂ)^((a:ℤ)-b)-1)*mixedEval x p.val.val = 0 by
      rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr hg)

section MixedLensFunctions

local instance : MulAction Circle Gravity.SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : Gravity.Transverse) 1))

def mixedLensRestriction (k a b : ℕ) : invariantBiforms k a b →ₗ[ℂ] (Gravity.Lens k → ℂ) where
  toFun p := Quotient.lift (fun s : Gravity.SevenSphere => mixedEval (fun i => s.val i) p.val.val.val) (by
    rintro x y ⟨g,h⟩; rw [← h]; exact p.property g (fun i => y.val i))
  map_add' := by
    intro p q; funext z; induction z using Quotient.inductionOn with | _ x =>
    change MvPolynomial.eval _ (p.val.val.val + q.val.val.val) = _
    rw [map_add]; rfl
  map_smul' := by
    intro r p; funext z; induction z using Quotient.inductionOn with | _ x =>
    change MvPolynomial.aeval _ (r • p.val.val.val) = _
    rw [map_smul]; rfl

theorem mixedLensRestriction_injective (k a b : ℕ) : Function.Injective (mixedLensRestriction k a b) := by
  intro p q h
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  apply mixedEval_injective
  funext x
  obtain ⟨r,s,hs⟩ := transverse_ray (WithLp.toLp 2 x)
  have hx : x = r • (fun j => s.val j) := congrArg (fun w : Gravity.Transverse => fun j => w j) hs
  have ht := congrFun h (Quotient.mk _ s)
  change mixedEval (fun j => s.val j) p.val.val.val = mixedEval (fun j => s.val j) q.val.val.val at ht
  change mixedEval x p.val.val.val = mixedEval x q.val.val.val
  rw [hx, mixedEval_smul p.val.val.property, mixedEval_smul q.val.val.property, ht]

/-- All mixed-bidegree multiplicities as linearly independent actual functions
    on S⁷/μₖ, with trace subtraction and the *signed* Hopf-charge projection. -/
theorem mixed_lens_harmonic_count (k a b : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (mixedLensRestriction k a b)) =
      if (k : ℤ) ∣ ((a : ℤ)-b) then
        (a+3).choose 3 * (b+3).choose 3 - (a+2).choose 3 * (b+2).choose 3 else 0 := by
  rw [LinearMap.finrank_range_of_inj (mixedLensRestriction_injective k a b)]
  by_cases h : (k : ℤ) ∣ ((a : ℤ)-b)
  · rw [if_pos h]
    have eq := (mixed_orbifold_sector k a b).trans (if_pos h)
    exact (congrArg (fun S : Submodule ℂ (harmonicBiforms a b) => Module.finrank ℂ S) eq).trans
      ((finrank_top ..).trans (harmonic_bidegree_dimension a b))
  · rw [if_neg h]
    have eq := (mixed_orbifold_sector k a b).trans (if_neg h)
    exact (congrArg (fun S : Submodule ℂ (harmonicBiforms a b) => Module.finrank ℂ S) eq).trans
      (finrank_bot ..)

/-- The traceless quadratic neutral harmonics survive at *every* positive
    level, even when the holomorphic degree-two maximal-charge modes do not. -/
theorem neutral_quadratic_multiplicity (k : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (mixedLensRestriction k 1 1)) = 15 := by
  rw [mixed_lens_harmonic_count]
  norm_num

end MixedLensFunctions


/-- Projection to fixed joint holomorphic and antiholomorphic degree. -/
def bipart (a b : ℕ) : MixedPolynomial →ₗ[ℂ] MixedPolynomial :=
  MvPolynomial.weightedHomogeneousComponent biWeight (a,b)

theorem bipart_mem (a b : ℕ) (p : MixedPolynomial) : bipart a b p ∈ biSpace a b :=
  MvPolynomial.weightedHomogeneousComponent_mem biWeight p (a,b)

theorem bipart_of_mem (a b : ℕ) {c d : ℕ} {p : MixedPolynomial} (h : p ∈ biSpace c d) :
    bipart a b p = if (a,b) = (c,d) then p else 0 :=
  MvPolynomial.weightedHomogeneousComponent_of_mem h

theorem biweight_total (e : MixedIndex →₀ ℕ) :
    (Finsupp.weight biWeight e).1 + (Finsupp.weight biWeight e).2 = e.degree := by
  rw [biWeight_eq]
  simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type, splitExponent]

/-- Every homogeneous polynomial of degree ℓ is the sum of *its own* bidegree
    projections, rather than an a priori collection of possible representations. -/
theorem total_degree_bipart_sum (ℓ : ℕ) {p : MixedPolynomial} (hp : p.IsHomogeneous ℓ) :
    ∑ i : Fin (ℓ+1), bipart i.val (ℓ-i.val) p = p := by
  classical
  apply MvPolynomial.ext
  intro e
  simp only [MvPolynomial.coeff_sum,bipart,MvPolynomial.coeff_weightedHomogeneousComponent]
  by_cases hz : p.coeff e = 0
  · simp [hz]
  let u := Finsupp.weight biWeight e
  have he : e.degree = ℓ := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp hz
  have hu : u.1+u.2 = ℓ := (biweight_total e).trans he
  let i : Fin (ℓ+1) := ⟨u.1,by omega⟩
  have hi : Finsupp.weight biWeight e = (i.val,ℓ-i.val) := by
    change u = (u.1,ℓ-u.1)
    exact Prod.ext rfl (by dsimp; omega)
  rw [Finset.sum_eq_single i, if_pos hi]
  · intro j _ hj
    apply if_neg
    intro h
    exact hj (Fin.ext (congrArg Prod.fst (h.symm.trans hi)))
  · simp

theorem trace_bipart (a b : ℕ) (p : MixedPolynomial) :
    mixedTrace (bipart (a+1) (b+1) p) = bipart a b (mixedTrace p) := by
  classical
  apply MvPolynomial.ext
  intro e
  simp only [mixedTrace_apply,MvPolynomial.coeff_sum,MvPolynomial.coeff_pderiv,bipart,
    MvPolynomial.coeff_weightedHomogeneousComponent,map_add,Finsupp.weight_single,one_smul]
  have hi (i : Fin 4) : (Finsupp.weight biWeight e + biWeight (.inl i) + biWeight (.inr i) = (a+1,b+1)) ↔
      Finsupp.weight biWeight e = (a,b) := by
    rcases h : Finsupp.weight biWeight e with ⟨c,d⟩
    simp [biWeight]
  simp_rw [hi]
  by_cases h : Finsupp.weight biWeight e = (a,b) <;> simp [h]

theorem bipart_preserves_tracefree (a b : ℕ) {p : MixedPolynomial} (hp : mixedTrace p = 0) :
    mixedTrace (bipart a b p) = 0 := by
  cases a with
  | zero => exact mixed_axis_trace_zero (bipart_mem ..) (Or.inl rfl)
  | succ a =>
    cases b with
    | zero => exact mixed_axis_trace_zero (bipart_mem ..) (Or.inr rfl)
    | succ b => rw [trace_bipart,hp,map_zero]

/-- Pullback by an actual Hopf rotation, on polynomials in the complexified
    real coordinates; w transforms with the conjugate phase. -/
def mixedPhase (g : Circle) : MixedPolynomial →ₐ[ℂ] MixedPolynomial :=
  MvPolynomial.aeval (Sum.elim (fun i => (g:ℂ) • MvPolynomial.X (Sum.inl (β:=Fin 4) i))
    (fun i => (star (g:ℂ)) • MvPolynomial.X (Sum.inr (α:=Fin 4) i)))

theorem mixedPhase_eval (g : Circle) (x : C4) (p : MixedPolynomial) :
    mixedEval x (mixedPhase g p) = mixedEval (g • x) p := by
  change MvPolynomial.aeval _ (MvPolynomial.aeval _ p) = MvPolynomial.aeval _ p
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : MixedIndex → ℂ => MvPolynomial.aeval f p)
  funext j
  cases j with
  | inl i => simp; rfl
  | inr i =>
    simp
    change star (g:ℂ) * star (x i) = star ((g:ℂ)*x i)
    rw [star_mul,mul_comm]

theorem mixedPhase_biform (g : Circle) {a b : ℕ} {p : MixedPolynomial} (hp : p ∈ biSpace a b) :
    mixedPhase g p = ((g:ℂ)^((a:ℤ)-b)) • p := by
  apply mixedEval_injective
  funext x
  change mixedEval x (mixedPhase g p) = (MvPolynomial.aeval _ (_ • p) : ℂ)
  rw [mixedPhase_eval, mixed_hopf_transform hp, map_smul]
  rfl

theorem bipart_phase (g : Circle) (a b : ℕ) (p : MixedPolynomial) :
    bipart a b (mixedPhase g p) = mixedPhase g (bipart a b p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    let u := Finsupp.weight biWeight e
    have hm : MvPolynomial.monomial e c ∈ biSpace u.1 u.2 :=
      MvPolynomial.isWeightedHomogeneous_monomial biWeight e c rfl
    rw [mixedPhase_biform g hm,map_smul,bipart_of_mem a b hm]
    split_ifs with h
    · exact (mixedPhase_biform g hm).symm
    · simp
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]

/-- Full polynomial harmonic sector at a fixed total degree on the residual
    quotient. No condition on bidegree enters the definition. -/
def totalModes (k ℓ : ℕ) : Submodule ℂ MixedPolynomial :=
  MvPolynomial.homogeneousSubmodule MixedIndex ℂ ℓ ⊓
    LinearMap.ker mixedTrace ⊓
    ⨅ g : residual k, LinearMap.ker ((mixedPhase g).toLinearMap - LinearMap.id)

theorem mem_totalModes {k ℓ : ℕ} (p : MixedPolynomial) :
    p ∈ totalModes k ℓ ↔ p.IsHomogeneous ℓ ∧ mixedTrace p = 0 ∧
      ∀ g : residual k, mixedPhase g p = p := by
  simp only [totalModes,Submodule.mem_inf,MvPolynomial.mem_homogeneousSubmodule,LinearMap.mem_ker,
    Submodule.mem_iInf,LinearMap.sub_apply,AlgHom.toLinearMap_apply,LinearMap.id_apply,sub_eq_zero]
  tauto

theorem biform_phase_fixed {k a b : ℕ} (p : invariantBiforms k a b) (g : residual k) :
    mixedPhase g p.val.val.val = p.val.val.val := by
  apply mixedEval_injective
  funext x
  exact (mixedPhase_eval g x _).trans (p.property g x)

def totalSplit (k ℓ : ℕ) (p : totalModes k ℓ) (i : Fin (ℓ+1)) :
    invariantBiforms k i.val (ℓ-i.val) := by
  obtain ⟨_,hz,hg⟩ := (mem_totalModes p.val).mp p.property
  refine ⟨⟨⟨bipart i.val (ℓ-i.val) p.val,bipart_mem ..⟩,bipart_preserves_tracefree _ _ hz⟩,?_⟩
  intro g x
  change mixedEval ((g:Circle) • x) (bipart _ _ p.val) = mixedEval x (bipart _ _ p.val)
  rw [← mixedPhase_eval, ← bipart_phase,hg]


def totalJoin (k ℓ : ℕ) (f : (i : Fin (ℓ+1)) → invariantBiforms k i.val (ℓ-i.val)) :
    totalModes k ℓ := by
  refine ⟨∑ i, (f i).val.val.val, (mem_totalModes _).mpr ⟨?_,?_,?_⟩⟩
  · apply (MvPolynomial.homogeneousSubmodule MixedIndex ℂ ℓ).sum_mem
    intro i _
    have hi : i.val ≤ ℓ := Nat.le_of_lt_succ i.isLt
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [Nat.add_sub_of_le hi] using biform_homogeneous (f i).val.val.property
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => (f i).val.property
  · intro g
    simp only [map_sum, biform_phase_fixed]

theorem totalSplit_val (k ℓ : ℕ) (p : totalModes k ℓ) (i : Fin (ℓ+1)) :
    (totalSplit k ℓ p i).val.val.val = bipart i.val (ℓ-i.val) p.val := rfl

/-- Complete fixed-degree splitting of the actual real-locus, tracefree,
    cyclic-invariant polynomial space into all its SU(4) bidegrees. -/
def totalModeBidegreeEquiv (k ℓ : ℕ) : totalModes k ℓ ≃ₗ[ℂ]
    ((i : Fin (ℓ+1)) → invariantBiforms k i.val (ℓ-i.val)) where
  toFun := totalSplit k ℓ
  invFun := totalJoin k ℓ
  left_inv := by
    intro p
    exact Subtype.ext (total_degree_bipart_sum ℓ ((mem_totalModes _).mp p.property).1)
  right_inv := by
    intro f
    funext i
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    rw [totalSplit_val]
    change bipart _ _ (∑ j, (f j).val.val.val) = (f i).val.val.val
    rw [map_sum, Finset.sum_eq_single i,bipart_of_mem _ _ (f i).val.val.property,if_pos rfl]
    · intro j _ hj
      rw [bipart_of_mem _ _ (f j).val.val.property,if_neg]
      exact fun eq => hj (Fin.ext (congrArg Prod.fst eq).symm)
    · simp
  map_add' := by
    intro p q; funext i; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact map_add _ _ _
  map_smul' := by
    intro r p; funext i; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact map_smul _ _ _

/-- This is the dimension of the complete fixed-ℓ polynomial sector, not a
    sum of representations merely expected to occur. -/
theorem total_orbifold_polynomial_count (k ℓ : ℕ) [NeZero k] :
    Module.finrank ℂ (totalModes k ℓ) = ∑ i : Fin (ℓ+1),
      if (k:ℤ) ∣ ((i.val:ℤ) - ((ℓ-i.val : ℕ):ℤ)) then
        (i.val+3).choose 3 * (ℓ-i.val+3).choose 3 -
        (i.val+2).choose 3 * (ℓ-i.val+2).choose 3 else 0 := by
  letI (i : Fin (ℓ+1)) : Module.Free ℂ (invariantBiforms k i.val (ℓ-i.val)) := by
    letI : AddCommGroup (invariantBiforms k i.val (ℓ-i.val)) := Module.addCommMonoidToAddCommGroup ℂ
    exact Module.Free.of_divisionRing ℂ _
  letI (i : Fin (ℓ+1)) : Module.Finite ℂ (invariantBiforms k i.val (ℓ-i.val)) := inferInstance
  rw [(totalModeBidegreeEquiv k ℓ).finrank_eq,Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [← LinearMap.finrank_range_of_inj (mixedLensRestriction_injective k i.val (ℓ-i.val)),
    mixed_lens_harmonic_count]

theorem transverse_real_ray (x : Gravity.Transverse) :
    ∃ (r : ℝ) (s : Gravity.SevenSphere), x = (r:ℂ) • s.val := by
  by_cases hx : x = 0
  · let b := EuclideanSpace.basisFun (Fin 4) ℂ
    refine ⟨0,⟨b 0, Metric.mem_sphere.mpr ?_⟩,by simp [hx]⟩
    rw [dist_zero_right, b.norm_eq_one]
  · have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    refine ⟨‖x‖,⟨(‖x‖⁻¹ : ℂ) • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩,?_⟩
    simp [smul_smul, hn]

theorem mixedEval_real_smul {ℓ : ℕ} {p : MixedPolynomial} (h : p.IsHomogeneous ℓ) (r : ℝ) (x : C4) :
    mixedEval ((r:ℂ) • x) p = (r:ℂ)^ℓ * mixedEval x p := by
  have he : (Sum.elim ((r:ℂ) • x) (fun j => star (((r:ℂ) • x) j)) : MixedIndex → ℂ) =
      (r:ℂ) • Sum.elim x (fun j => star (x j)) := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      change star ((r:ℂ)*x i) = (r:ℂ)*star (x i)
      simp [mul_comm]
  rw [mixedEval,he,h.eval_smul]; rfl

section TotalLensFunctions

local instance : MulAction Circle Gravity.SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : Gravity.Transverse) 1))

def totalLensRestriction (k ℓ : ℕ) : totalModes k ℓ →ₗ[ℂ] (Gravity.Lens k → ℂ) where
  toFun p := Quotient.lift (fun s : Gravity.SevenSphere => mixedEval (fun i => s.val i) p.val) (by
    rintro x y ⟨g,h⟩; rw [← h]
    exact (mixedPhase_eval g (fun i => y.val i) p.val).symm.trans
      (congrArg (mixedEval (fun i => y.val i)) (((mem_totalModes _).mp p.property).2.2 g)))
  map_add' := by
    intro p q; funext z; induction z using Quotient.inductionOn with | _ x =>
    change MvPolynomial.eval _ (p.val+q.val) = _; rw [map_add]; rfl
  map_smul' := by
    intro r p; funext z; induction z using Quotient.inductionOn with | _ x =>
    change MvPolynomial.aeval _ (r • p.val) = _; rw [map_smul]; rfl

theorem totalLensRestriction_injective (k ℓ : ℕ) : Function.Injective (totalLensRestriction k ℓ) := by
  intro p q h; apply Subtype.ext; apply mixedEval_injective
  funext x
  obtain ⟨r,s,hs⟩ := transverse_real_ray (WithLp.toLp 2 x)
  have hx : x = (r:ℂ) • (fun j => s.val j) := congrArg (fun w : Gravity.Transverse => fun j => w j) hs
  have ht := congrFun h (Quotient.mk _ s)
  change mixedEval (fun j => s.val j) p.val = mixedEval (fun j => s.val j) q.val at ht
  change mixedEval x p.val = mixedEval x q.val
  rw [hx,mixedEval_real_smul ((mem_totalModes _).mp p.property).1,
    mixedEval_real_smul ((mem_totalModes _).mp q.property).1,ht]

/-- Sum over all surviving charges at a single level ℓ on the true lens space,
    with a proof that projective restriction introduces no cross-bidegree
    linear dependencies. This concerns polynomial spherical harmonics. -/
theorem full_lens_polynomial_count (k ℓ : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (totalLensRestriction k ℓ)) = ∑ i : Fin (ℓ+1),
      if (k:ℤ) ∣ ((i.val:ℤ) - ((ℓ-i.val : ℕ):ℤ)) then
        (i.val+3).choose 3 * (ℓ-i.val+3).choose 3 -
        (i.val+2).choose 3 * (ℓ-i.val+2).choose 3 else 0 := by
  rw [LinearMap.finrank_range_of_inj (totalLensRestriction_injective k ℓ),total_orbifold_polynomial_count]

/-- The complete quadratic polynomial multiplet has the two extra
    charge ±2 tens at k=1,2. Exactly the neutral traceless fifteen remain for
    k≥3. No BPS assertion is inferred just from this dimension. -/
theorem quadratic_lens_enhancement (k : ℕ) [NeZero k] :
    Module.finrank ℂ (LinearMap.range (totalLensRestriction k 2)) =
      if k = 1 ∨ k = 2 then 35 else 15 := by
  have hd : (k:ℤ) ∣ (2:ℤ) ↔ k = 1 ∨ k = 2 := by
    exact_mod_cast Nat.dvd_prime Nat.prime_two
  rw [full_lens_polynomial_count]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  by_cases h : k = 1 ∨ k = 2
  · have h' := hd.mpr h
    norm_num [h,h',Nat.choose]
  · have h' := mt hd.mp h
    norm_num [h,h',Nat.choose]

end TotalLensFunctions

/-- The coefficient matrix labels the neutral quadratic polynomial.  This is
    polarization, not an identification between unrelated sets of dimension 15. -/
def flavorPoly (A : ColorMatrix 4) : MixedPolynomial :=
  ∑ a, ∑ b, (A a b) • (MvPolynomial.X (.inl a) * MvPolynomial.X (.inr b))

theorem flavorPoly_biform (A : ColorMatrix 4) : flavorPoly A ∈ biSpace 1 1 := by
  apply (biSpace 1 1).sum_mem
  intro a _
  apply (biSpace 1 1).sum_mem
  intro b _
  apply (biSpace 1 1).smul_mem
  exact (MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inl a)).mul
    (MvPolynomial.isWeightedHomogeneous_X ℂ biWeight (.inr b))

def flavorMap : ColorMatrix 4 →ₗ[ℂ] biSpace 1 1 where
  toFun A := ⟨flavorPoly A,flavorPoly_biform A⟩
  map_add' := by
    intro A B; apply Subtype.ext
    simp [flavorPoly,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro r A; apply Subtype.ext
    simp [flavorPoly,smul_smul,Finset.smul_sum]

theorem flavorPoly_derivatives (A : ColorMatrix 4) (i j : Fin 4) :
    MvPolynomial.pderiv (.inl i) (MvPolynomial.pderiv (.inr j) (flavorPoly A)) =
      MvPolynomial.C (A i j) := by
  classical
  simp [flavorPoly,MvPolynomial.pderiv_X,Pi.single_apply,mul_ite,MvPolynomial.smul_eq_C_mul]

theorem flavor_trace_contraction (A : ColorMatrix 4) :
    mixedTrace (flavorPoly A) = MvPolynomial.C (Matrix.trace A) := by
  simp [mixedTrace_apply,flavorPoly_derivatives,Matrix.trace]

theorem flavorMap_bijective : Function.Bijective flavorMap := by
  have hi : Function.Injective flavorMap := by
    intro A B h
    ext i j
    have hD := congrArg (fun p : biSpace 1 1 =>
      MvPolynomial.pderiv (Sum.inl (β:=Fin 4) i) (MvPolynomial.pderiv (Sum.inr (α:=Fin 4) j) p.val)) h
    exact MvPolynomial.C_injective (σ:=MixedIndex) ℂ
      ((flavorPoly_derivatives A i j).symm.trans (hD.trans (flavorPoly_derivatives B i j)))
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [biform_dimension,Module.finrank_matrix]
  norm_num [Nat.choose]

/-- Every neutral quadratic harmonic is generated by a unique traceless
    flavor matrix; these are precisely 15 independent linear combinations
    of the polarized gauge-invariant meson operators. -/
theorem neutral_flavor_realization (k : ℕ) (p : invariantBiforms k 1 1) :
    ∃! A : ColorMatrix 4, flavorPoly A = p.val.val.val ∧ Matrix.trace A = 0 := by
  obtain ⟨A,hA⟩ := flavorMap_bijective.surjective p.val.val
  have he : flavorPoly A = p.val.val.val := congrArg Subtype.val hA
  have hz : mixedTrace p.val.val.val = 0 := p.val.property
  refine ⟨A,⟨he,?_⟩,?_⟩
  · apply MvPolynomial.C_injective (σ:=MixedIndex)
    rw [← flavor_trace_contraction,he,hz,map_zero]
  · intro B hB
    exact flavorMap_bijective.injective (Subtype.ext (hB.1.trans he.symm))

/-- A genuine non-Abelian local scalar bilinear, before diagonalization: the
    color trace is gauge invariant for arbitrary four matter matrices. -/
def flavoredMeson {n : ℕ} (A : ColorMatrix 4) (Y : Fin 4 → ColorMatrix n) : ℂ :=
  ∑ a, ∑ b, A a b * Matrix.trace (Y a * star (Y b))

theorem flavoredMeson_gauge {n : ℕ} (A : ColorMatrix 4) (Y : Fin 4 → ColorMatrix n)
    (g : UN n × UN n) : flavoredMeson A (fun a => bifundamental g (Y a)) = flavoredMeson A Y := by
  simp [flavoredMeson,meson_invariant]

theorem flavorPoly_eval (A : ColorMatrix 4) (x : C4) :
    mixedEval x (flavorPoly A) = ∑ a, ∑ b, A a b * (x a * star (x b)) := by
  change MvPolynomial.aeval _ (∑ a, ∑ b, _ • _) = _
  simp

/-- On a diagonal brane vacuum the finite-rank gauge invariant is the sum of
    evaluations of exactly the one-brane flavor polynomial, including
    coincident eigenvalues. Paired with the previous uniqueness statement,
    every neutral quadratic lens harmonic has such a color-trace realization. -/
theorem flavoredMeson_diagonal {n : ℕ} (A : ColorMatrix 4) (x : Fin n → C4) :
    flavoredMeson A (fun a => Matrix.diagonal (fun i => x i a)) =
      ∑ i, mixedEval (x i) (flavorPoly A) := by
  classical
  simp only [flavoredMeson, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Pi.star_apply,
    flavorPoly_eval,Finset.mul_sum]
  calc
    _ = ∑ a : Fin 4, ∑ i : Fin n, ∑ b : Fin 4, A a b * (x i a * star (x i b)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm


/-- Going from independent real ambient coordinates to (z,w) and back is
    the identity on every ambient polynomial, not just those already built
    as holomorphic lifts. -/
theorem mixedLift_right_inv (P : AmbientPolynomial) : mixedLift (mixedUnlift P) = P := by
  have hi : (-Complex.I/2)*Complex.I = 1/2 := by
    rw [div_mul_eq_mul_div,neg_mul,Complex.I_mul_I,neg_neg]
  have hc : mixedLift.comp mixedUnlift = AlgHom.id ℂ AmbientPolynomial := by
    apply MvPolynomial.algHom_ext
    rintro ⟨b,i⟩
    cases b <;> simp only [AlgHom.comp_apply,mixedUnlift,MvPolynomial.aeval_X,Bool.false_eq_true,
      ite_false,ite_true,map_smul,map_add,map_sub,mixedLift,Sum.elim_inl,Sum.elim_inr,
      holVar,antiVar,← MvPolynomial.smul_eq_C_mul,AlgHom.id_apply,smul_add,smul_sub,smul_smul,hi] <;> module
  exact DFunLike.congr_fun hc P

theorem mixedUnlift_left_inv (p : MixedPolynomial) : mixedUnlift (mixedLift p) = p :=
  mixedLift_injective (mixedLift_right_inv _)

def realComplexPolynomialEquiv : MixedPolynomial ≃ₐ[ℂ] AmbientPolynomial :=
  AlgEquiv.ofBijective mixedLift ⟨mixedLift_injective,fun P => ⟨mixedUnlift P,mixedLift_right_inv P⟩⟩

theorem mixedLift_total_homogeneous {ℓ : ℕ} {p : MixedPolynomial} (hp : p.IsHomogeneous ℓ) :
    (mixedLift p).IsHomogeneous ℓ := by
  have hv (t : MixedIndex) : ((Sum.elim holVar antiVar) t).IsHomogeneous 1 := by
    cases t with
    | inl i => exact (MvPolynomial.isHomogeneous_X ℂ (false,i)).add ((MvPolynomial.isHomogeneous_X ℂ (true,i)).C_mul _)
    | inr i => exact (MvPolynomial.isHomogeneous_X ℂ (false,i)).sub ((MvPolynomial.isHomogeneous_X ℂ (true,i)).C_mul _)
  simpa [mixedLift] using hp.aeval _ hv

theorem mixedUnlift_total_homogeneous {ℓ : ℕ} {P : AmbientPolynomial} (hP : P.IsHomogeneous ℓ) :
    (mixedUnlift P).IsHomogeneous ℓ := by
  let f : RealEight → MixedPolynomial := fun u =>
    if u.1 then (-Complex.I/2) • (MvPolynomial.X (Sum.inl (β:=Fin 4) u.2) - MvPolynomial.X (Sum.inr (α:=Fin 4) u.2))
    else (1/2 : ℂ) • (MvPolynomial.X (Sum.inl (β:=Fin 4) u.2) + MvPolynomial.X (Sum.inr (α:=Fin 4) u.2))
  have hf (u : RealEight) : (f u).IsHomogeneous 1 := by
    rcases u with ⟨b,i⟩
    have hz : (MvPolynomial.X (Sum.inl (β:=Fin 4) i) : MixedPolynomial).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℂ _
    have hw : (MvPolynomial.X (Sum.inr (α:=Fin 4) i) : MixedPolynomial).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℂ _
    cases b
    · simp only [f,Bool.false_eq_true,ite_false,MvPolynomial.smul_eq_C_mul]
      exact (hz.add hw).C_mul _
    · simp only [f,ite_true,MvPolynomial.smul_eq_C_mul]
      exact (hz.sub hw).C_mul _
  simpa [mixedUnlift, f] using hP.aeval f hf

/-- The modes counted above are *exactly* all invariant ambient homogeneous
    harmonic polynomials in the eight real coordinates with complex
    coefficients, not a subfamily introduced by the use of biforms. This
    statement is not the analytic completeness theorem for L² harmonics. -/
theorem ambient_polynomial_modes_iff (k ℓ : ℕ) (P : AmbientPolynomial) :
    mixedUnlift P ∈ totalModes k ℓ ↔
      P.IsHomogeneous ℓ ∧ flatLaplacian P = 0 ∧ ∀ (g : residual k) (x : C4),
      MvPolynomial.eval (realCoords (g • x)) P = MvPolynomial.eval (realCoords x) P := by
  rw [mem_totalModes]
  have ev (x : C4) : MvPolynomial.eval (realCoords x) P = mixedEval x (mixedUnlift P) := by
    simpa only [mixedLift_right_inv] using eval_mixedLift_realCoords x (mixedUnlift P)
  have tr : flatLaplacian P = 4 * mixedLift (mixedTrace (mixedUnlift P)) := by
    simpa only [mixedLift_right_inv] using mixed_laplacian_intertwines (mixedUnlift P)
  constructor
  · rintro ⟨hd,hz,hg⟩
    refine ⟨by simpa only [mixedLift_right_inv] using mixedLift_total_homogeneous hd,?_,?_⟩
    · rw [tr,hz,map_zero,mul_zero]
    · intro g x
      exact (ev (g • x)).trans ((mixedPhase_eval (g:Circle) x _).symm.trans
        ((congrArg (mixedEval x) (hg g)).trans (ev x).symm))
  · rintro ⟨hd,hz,hg⟩
    refine ⟨mixedUnlift_total_homogeneous hd,?_,?_⟩
    · rw [tr] at hz
      apply mixedLift_injective
      rw [map_zero]
      exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
    · intro g; apply mixedEval_injective; funext x
      change mixedEval x (mixedPhase g (mixedUnlift P)) = _
      exact (mixedPhase_eval (g:Circle) x _).trans ((ev (g • x)).symm.trans ((hg g x).trans (ev x)))


/-- Flavor Gram operator before its SU(4) singlet is removed. -/
def mesonMatrix {n : ℕ} (Y : Fin 4 → ColorMatrix n) : ColorMatrix 4 :=
  fun a b => Matrix.trace (Y a * star (Y b))

def flavorRotate {n : ℕ} (u : ColorMatrix 4) (Y : Fin 4 → ColorMatrix n) : Fin 4 → ColorMatrix n :=
  fun a => ∑ c, (u a c) • (Y c)

def adjointProjection (M : ColorMatrix 4) : ColorMatrix 4 :=
  M - (Matrix.trace M/4) • (1 : ColorMatrix 4)

/-- Explicit subtraction of the singlet, with the SU(4) normalization 1/4. -/
theorem adjointProjection_traceless (M : ColorMatrix 4) : Matrix.trace (adjointProjection M) = 0 := by
  simp [adjointProjection]

theorem adjointProjection_fixed (M : ColorMatrix 4) (h : Matrix.trace M = 0) : adjointProjection M = M := by
  simp [adjointProjection,h]

theorem mesonMatrix_gauge {n : ℕ} (g : UN n × UN n) (Y : Fin 4 → ColorMatrix n) :
    mesonMatrix (fun a => bifundamental g (Y a)) = mesonMatrix Y := by
  ext a b; exact meson_invariant g (Y a) (Y b)

/-- Flavor rotations conjugate the non-Abelian meson, before making a vacuum
    choice. The congruence identity actually holds without unitarity. -/
theorem mesonMatrix_flavor {n : ℕ} (u : ColorMatrix 4) (Y : Fin 4 → ColorMatrix n) :
    mesonMatrix (flavorRotate u Y) = u * mesonMatrix Y * star u := by
  ext a b
  simp only [mesonMatrix,flavorRotate,star_sum,star_smul,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,Matrix.trace_sum,Matrix.trace_smul,Matrix.mul_apply,Matrix.star_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem adjointProjection_unitary (u : UN 4) (M : ColorMatrix 4) :
    adjointProjection (u.val*M*star u.val) = u.val*adjointProjection M*star u.val := by
  have tr : Matrix.trace (u.val*M*star u.val) = Matrix.trace M := by
    rw [Matrix.trace_mul_cycle,Matrix.UnitaryGroup.star_mul_self,one_mul]
  simp only [adjointProjection,tr,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,
    (Unitary.mem_iff.mp u.property).2]

/-- The traceless physical composite is color gauge invariant and transforms
    by the actual adjoint conjugation law for every unitary flavor rotation,
    in particular its special-unitary subgroup. -/
theorem neutral_meson_adjoint_covariance {n : ℕ} (u : UN 4) (g : UN n × UN n) (Y : Fin 4 → ColorMatrix n) :
    adjointProjection (mesonMatrix (flavorRotate u.val (fun a => bifundamental g (Y a)))) =
      u.val * adjointProjection (mesonMatrix Y) * star u.val := by
  rw [mesonMatrix_flavor,mesonMatrix_gauge,adjointProjection_unitary]

/-- The normalized SU(4) tensor gives the correct projection on diagonal
    branes too, including the often-missed -δᵃ_b |z|²/4 singlet subtraction. -/
theorem adjoint_meson_diagonal {n : ℕ} (x : Fin n → C4) (a b : Fin 4) :
    adjointProjection (mesonMatrix (fun j => Matrix.diagonal (fun i => x i j))) a b =
      (∑ i, x i a * star (x i b)) -
        ((∑ j, ∑ i, x i j * star (x i j)) / 4) * (if a=b then 1 else 0) := by
  classical
  simp [adjointProjection,mesonMatrix,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal,Matrix.trace,Matrix.one_apply]

end
end AdS4CFT3.ABJM

#print axioms AdS4CFT3.ABJM.bifundamental_comp
#print axioms AdS4CFT3.ABJM.bifundamental_identity
#print axioms AdS4CFT3.ABJM.abelian_superpotential_zero
#print axioms AdS4CFT3.ABJM.opposite_level_mixed_pairing
#print axioms AdS4CFT3.ABJM.mem_residual_iff
#print axioms AdS4CFT3.ABJM.slice_orbit_iff
#print axioms AdS4CFT3.ABJM.photon_root
#print axioms AdS4CFT3.ABJM.residual_angles
#print axioms AdS4CFT3.ABJM.sliceMap_bijective
#print axioms AdS4CFT3.ABJM.rankOneModuliEquiv
#print axioms AdS4CFT3.ABJM.scalar_action_free_off_origin

#print axioms AdS4CFT3.ABJM.fundamental_identity
#print axioms AdS4CFT3.ABJM.triple_product_covariant
#print axioms AdS4CFT3.ABJM.bracket_covariant
#print axioms AdS4CFT3.ABJM.meson_invariant
#print axioms AdS4CFT3.ABJM.rootsResidualEquiv
#print axioms AdS4CFT3.ABJM.cyclicResidualEquiv
#print axioms AdS4CFT3.ABJM.count_spin_weights_one
#print axioms AdS4CFT3.ABJM.count_spin_weights_two
#print axioms AdS4CFT3.ABJM.spin_weight_criterion
#print axioms AdS4CFT3.ABJM.count_spin_weights_above_two

#print axioms AdS4CFT3.ABJM.residualGenerator_pow_eq_one_iff
#print axioms AdS4CFT3.ABJM.residual_character_trivial_iff
#print axioms AdS4CFT3.ABJM.coeff_phasePull
#print axioms AdS4CFT3.ABJM.eval_phasePull
#print axioms AdS4CFT3.ABJM.coordinate_selection_rule

#print axioms AdS4CFT3.ABJM.contracted_upsilon
#print axioms AdS4CFT3.ABJM.upsilon_zero_iff_triples
#print axioms AdS4CFT3.ABJM.potential_zero_iff_triples
#print axioms AdS4CFT3.ABJM.right_grams_commute
#print axioms AdS4CFT3.ABJM.diagonal_vacuum

#print axioms AdS4CFT3.ABJM.diagonalSpectrum_eq_iff
#print axioms AdS4CFT3.ABJM.diagonalSpectrum_surjective
#print axioms AdS4CFT3.ABJM.diagonalModuliEquiv

#print axioms AdS4CFT3.ABJM.joint_right_gram_basis

#print axioms AdS4CFT3.ABJM.vacuum_biunitary_normal_form
#print axioms AdS4CFT3.ABJM.vacuum_simultaneously_diagonal

#print axioms AdS4CFT3.ABJM.vacuum_iff_unitary_orbit_diagonal

#print axioms AdS4CFT3.ABJM.unitary_orbit_diagonal_iff

#print axioms AdS4CFT3.ABJM.diagonalABJMModuliEquiv

#print axioms AdS4CFT3.ABJM.orbifold_holomorphic_hilbert_function

#print axioms AdS4CFT3.ABJM.rankOneModuliHomeomorph

#print axioms AdS4CFT3.ABJM.diagonalABJMModuliHomeomorph

#print axioms AdS4CFT3.ABJM.holomorphic_lift_harmonic

#print axioms AdS4CFT3.ABJM.sphereCasimir_harmonic_homogeneous
#print axioms AdS4CFT3.ABJM.holomorphic_sphere_eigenvalue

#print axioms AdS4CFT3.ABJM.lens_holomorphic_mode_count
#print axioms AdS4CFT3.ABJM.eval_holomorphicLift_realCoords

#print axioms AdS4CFT3.ABJM.m2_metric_flux_decouple
#print axioms AdS4CFT3.ABJM.chiral_quantization_branches
#print axioms AdS4CFT3.ABJM.projected_chiral_mode_multiplicity

#print axioms AdS4CFT3.ABJM.metricFluxEigenfieldEquiv
#print axioms AdS4CFT3.ABJM.m2_degree_one_exception
#print axioms AdS4CFT3.ABJM.m2_degree_zero_breathing

#print axioms AdS4CFT3.ABJM.oneBodyPrimitiveEquiv
#print axioms AdS4CFT3.ABJM.finiteN_additive_holomorphic_count
#print axioms AdS4CFT3.ABJM.two_brane_trace_identity

#print axioms AdS4CFT3.ABJM.biform_dimension
#print axioms AdS4CFT3.ABJM.biform_fischer_commutator

#print axioms AdS4CFT3.ABJM.mixedTrace_surjective
#print axioms AdS4CFT3.ABJM.mixed_harmonic_dimension

#print axioms AdS4CFT3.ABJM.mixedLift_injective
#print axioms AdS4CFT3.ABJM.mixedEval_injective
#print axioms AdS4CFT3.ABJM.mixed_hopf_transform
#print axioms AdS4CFT3.ABJM.residual_int_character_iff

#print axioms AdS4CFT3.ABJM.mixed_laplacian_intertwines
#print axioms AdS4CFT3.ABJM.mixed_sphere_harmonic
#print axioms AdS4CFT3.ABJM.harmonic_bidegree_dimension

#print axioms AdS4CFT3.ABJM.mixed_orbifold_sector
#print axioms AdS4CFT3.ABJM.mixed_lens_harmonic_count
#print axioms AdS4CFT3.ABJM.neutral_quadratic_multiplicity

#print axioms AdS4CFT3.ABJM.total_degree_bipart_sum
#print axioms AdS4CFT3.ABJM.bipart_preserves_tracefree
#print axioms AdS4CFT3.ABJM.bipart_phase

#print axioms AdS4CFT3.ABJM.quadratic_lens_enhancement
#print axioms AdS4CFT3.ABJM.neutral_flavor_realization
#print axioms AdS4CFT3.ABJM.flavoredMeson_diagonal

#print axioms AdS4CFT3.ABJM.ambient_polynomial_modes_iff

#print axioms AdS4CFT3.ABJM.neutral_meson_adjoint_covariance
#print axioms AdS4CFT3.ABJM.adjoint_meson_diagonal
