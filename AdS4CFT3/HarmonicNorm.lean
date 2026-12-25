import Mathlib.GroupTheory.Perm.DomMulAct
import AdS4CFT3.ABJMHilbert
import AdS4CFT3.SphereInvariance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.Isometry

/-! # Exact holomorphic angular overlaps on the ABJM lens space
The volume is the quotient round volume, not an arbitrarily normalized invariant measure.
These overlaps are internal Kaluza–Klein angular factors, not SCFT three-point coefficients. -/
namespace AdS4CFT3.HarmonicNorm
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
open Gravity
abbrev Row := Fin 4 → ℕ
def weight (a : Row) := ∑ i, a i
def multiFact (a : Row) : ℝ := ∏ i, (a i).factorial
def absMon (a : Row) (x : Transverse) : ℝ := ∏ i, ‖x i‖^(2*a i)
def gauss (a : Row) (x : Transverse) : ℝ := absMon a x * Real.exp (-(‖x‖^2))
def mon (a : Row) (x : Transverse) : ℂ := ∏ i, (x i)^(a i)

theorem gaussian_one_complex (m : ℕ) :
    (∫ x : ℂ, ‖x‖^(2*m) * Real.exp (-(‖x‖^2))) = Real.pi * m.factorial := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=((2*m:ℕ):ℝ))
    (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [show (((2*m:ℕ):ℝ)+2)/2 = (m:ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at h
  simpa [Real.rpow_natCast, Real.rpow_two] using h

theorem gaussian_radial (m : ℕ) :
    (∫ r in Ioi (0:ℝ), r^(2*m+1) * Real.exp (-(r^2))) = (m.factorial:ℝ)/2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p:=2) (q:=((2*m+1:ℕ):ℝ))
    (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [show (((2*m+1:ℕ):ℝ)+1)/2 = (m:ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at h
  simpa [Real.rpow_natCast, Real.rpow_two, div_eq_mul_inv, mul_comm] using h

theorem finrank_transverse : Module.finrank ℝ Transverse = 8 := by
  rw [finrank_real_of_complex Transverse]; simp [Transverse]

theorem gaussian_product (a : Row) :
    (∫ z : Fin 4 → ℂ, gauss a (WithLp.toLp 2 z)) = Real.pi^4 * multiFact a := by
  have he (z : Fin 4 → ℂ) : gauss a (WithLp.toLp 2 z) =
      ∏ i, (‖z i‖^(2*a i) * Real.exp (-(‖z i‖^2))) := by
    rw [gauss, PiLp.norm_sq_eq_of_L2, ← Finset.sum_neg_distrib, Real.exp_sum,
      Finset.prod_mul_distrib]
    rfl
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : Fin 4) (z : ℂ) =>
    ‖z‖^(2*a i) * Real.exp (-(‖z‖^2)))]
  simp_rw [gaussian_one_complex]
  simp [multiFact, Finset.prod_mul_distrib]

def coords : (Fin 4 → ℂ) ≃L[ℝ] Transverse :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℂ)).symm

theorem coords_preserving : MeasurePreserving coords := by
  let μ := Measure.map coords (volume : Measure (Fin 4 → ℂ))
  let ν := (volume : Measure Transverse)
  let c := Measure.addHaarScalarFactor μ ν
  have hμ : μ = c • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  have hfun (f : Transverse → ℝ) :
      (∫ x : Fin 4 → ℂ, f (coords x)) = (c : ℝ) * ∫ x : Transverse, f x := by
    calc
      _ = ∫ x, f x ∂μ := (integral_map_equiv coords.toHomeomorph.toMeasurableEquiv f).symm
      _ = _ := by rw [hμ, integral_smul_nnreal_measure]; rfl
  have hp := gaussian_product (0:Row)
  have hc := hfun (gauss (0:Row))
  change (∫ x : Fin 4 → ℂ, gauss 0 (WithLp.toLp 2 x)) = _ at hc
  rw [hp] at hc
  have hz := GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=Transverse) (b:=1) zero_lt_one
  rw [finrank_transverse] at hz
  norm_num at hz
  have hg : (∫ z : Transverse, gauss 0 z) = Real.pi^4 := by
    simpa [gauss,absMon] using hz
  rw [hg] at hc
  simp [multiFact] at hc
  have hcone : (c : ℝ) = 1 := by nlinarith [pow_pos Real.pi_pos 4]
  have hc' : c=1 := NNReal.coe_injective (by simpa using hcone)
  exact ⟨coords.continuous.measurable,by change μ = ν; rw [hμ,hc',one_smul]⟩

theorem gaussian_ambient (a : Row) :
    (∫ x : Transverse, gauss a x) = Real.pi^4 * multiFact a := by
  rw [← coords_preserving.integral_comp coords.toHomeomorph.measurableEmbedding]
  exact gaussian_product a

local instance : IsFiniteMeasure sphereAngular := inferInstanceAs (IsFiniteMeasure ((volume:Measure Transverse).toSphere))

theorem absMon_smul (a : Row) (s : Transverse) {r : ℝ} (hr : 0≤r) :
    absMon a (r • s) = r^(2*weight a) * absMon a s := by
  simp only [absMon, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, weight, Finset.mul_sum]

theorem radial_weight (d : ℕ) :
    (∫ r : Ioi (0:ℝ), (r.val)^(2*d) * Real.exp (-(r.val^2)) ∂Measure.volumeIoiPow 7) =
      ((d+3).factorial:ℝ)/2 := by
  rw [Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
      integral_subtype_comap measurableSet_Ioi
        (fun a : ℝ => Real.toNNReal (a^7) • (a^(2*d) * Real.exp (-(a^2))))]
  rotate_left
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal
  rw [← gaussian_radial (d+3)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul,
    ← mul_assoc, ← pow_add]
  congr 2; omega

theorem polar_split (a : Row) :
    (∫ x : Transverse, gauss a x) = (∫ s : SevenSphere, absMon a s.val ∂sphereAngular) *
      ((weight a+3).factorial:ℝ)/2 := by
  let e := homeomorphUnitSphereProd Transverse
  have hp (p : SevenSphere × Ioi (0:ℝ)) : gauss a (e.symm p).val =
      absMon a p.1.val * (p.2.val^(2*weight a) * Real.exp (-(p.2.val^2))) := by
    change gauss a ((homeomorphUnitSphereProd Transverse).symm p).val = _
    rw [homeomorphUnitSphereProd_symm_apply_coe, gauss, absMon_smul _ _ p.2.property.le,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg p.2.property.le,
      mem_sphere_zero_iff_norm.mp p.1.property, mul_one]
    ring
  calc
    _ = ∫ x : ({0}ᶜ : Set Transverse), gauss a x.val ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => gauss a x),
        restrict_compl_singleton]
    _ = ∫ p, gauss a (e.symm p).val ∂sphereAngular.prod (Measure.volumeIoiPow 7) := by
      have h := (volume : Measure Transverse).measurePreserving_homeomorphUnitSphereProd.integral_comp
        e.measurableEmbedding (fun p => gauss a (e.symm p).val)
      simpa only [e, Homeomorph.symm_apply_apply, finrank_transverse, show 8-1=7 from rfl, sphereAngular] using h
    _ = _ := by
      simp_rw [hp]
      rw [integral_prod_mul (fun s : SevenSphere => absMon a s.val)
        (fun r : Ioi (0:ℝ) => r.val^(2*weight a) * Real.exp (-(r.val^2))), radial_weight]
      ring

theorem sphere_absMon (a : Row) :
    (∫ s : SevenSphere, absMon a s.val ∂sphereAngular) =
      2 * Real.pi^4 * multiFact a / (weight a+3).factorial := by
  have h := polar_split a
  rw [gaussian_ambient] at h
  have hf : (0:ℝ) < (weight a+3).factorial := by positivity
  apply (eq_div_iff (ne_of_gt hf)).mpr
  linarith

/-- Independent unitary phase rotations in the four complex coordinate planes. -/
def torusRotation (g : Fin 4 → Circle) : Transverse ≃ₗᵢ[ℝ] Transverse :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => rotation (g i)
def overlap (a b : Row) (s : SevenSphere) : ℂ := mon a s.val * conj (mon b s.val)

theorem mon_torus (g : Fin 4 → Circle) (a : Row) (x : Transverse) :
    mon a (torusRotation g x) = (∏ i, (g i : ℂ)^(a i)) * mon a x := by
  simp only [mon,torusRotation,LinearIsometryEquiv.piLpCongrRight_apply,WithLp.ofLp_toLp,
    rotation_apply,mul_pow,Finset.prod_mul_distrib]

theorem phase_pair (g : Circle) (m n : ℕ) :
    (g:ℂ)^m * conj ((g:ℂ)^n) = (g:ℂ)^((m:ℤ)-n) := by
  rw [map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_sub₀ (Circle.coe_ne_zero _)]
  simp [div_eq_mul_inv]

theorem sphere_offdiagonal (a b : Row) (hab : a≠b) :
    (∫ s : SevenSphere, overlap a b s ∂sphereAngular) = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := by simpa [funext_iff] using hab
  by_contra h
  apply hj
  have hc : (a j:ℤ) - b j = 0 := (ABJM.Hilbert.circle_character_zero_iff _).mp <| by
    intro t
    let g : Fin 4 → Circle := fun i => if i=j then t else 1
    let A := torusRotation g
    have he (u : Row) : (∏ i, (g i : ℂ)^(u i)) = (t:ℂ)^(u j) := by
      rw [Finset.prod_eq_single j]
      · simp [g]
      · intro i _ hij; simp [g,hij]
      · simp
    have hv (s : SevenSphere) : overlap a b (SphereInvariance.onSphere A s) =
        (t:ℂ)^((a j:ℤ)-b j) * overlap a b s := by
      change mon a (torusRotation g s.val) * conj (mon b (torusRotation g s.val)) = _
      rw [mon_torus,mon_torus,he,he,map_mul,← phase_pair]
      unfold overlap; ring
    have ht := (SphereInvariance.angular_preserving A).integral_comp
      (SphereInvariance.onSphere A).measurableEmbedding (overlap a b)
    change (∫ s, overlap a b (SphereInvariance.onSphere A s) ∂sphereAngular) =
      ∫ s, overlap a b s ∂sphereAngular at ht
    simp_rw [hv] at ht
    rw [integral_const_mul] at ht
    exact mul_right_cancel₀ h (ht.trans (one_mul _).symm)
  omega

theorem absMon_eq (a : Row) (x : Transverse) : ‖mon a x‖^2 = absMon a x := by
  simp only [mon,absMon,norm_prod,norm_pow,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← pow_mul, Nat.mul_comm]

theorem sphere_overlap (a b : Row) :
    (∫ s : SevenSphere, overlap a b s ∂sphereAngular) =
      if a=b then ((2 * Real.pi^4 * multiFact a / (weight a+3).factorial : ℝ):ℂ) else 0 := by
  split
  · rename_i h; subst b
    simp_rw [overlap,Complex.mul_conj', ← Complex.ofReal_pow, absMon_eq]
    rw [integral_complex_ofReal,sphere_absMon]
  · exact sphere_offdiagonal _ _ ‹_›


/-- Monomials in the very same graded coordinate space used by the protected-mode count. -/
def homogeneousMon {k : ℕ} [NeZero k] (a : Row) (h : k ∣ weight a) :
    ABJM.homogeneousInvariants k (weight a) :=
  ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1,by
    rw [ABJM.homogeneousInvariants_eq, ite_eq_left h]
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_sum]; rfl⟩

def lensMon {k : ℕ} [NeZero k] (a : Row) (h : k ∣ weight a) : Lens k → ℂ :=
  ABJM.lensRestriction k (weight a) (homogeneousMon a h)

theorem lensMon_mk {k : ℕ} [NeZero k] (a : Row) (h : k ∣ weight a) (s : SevenSphere) :
    lensMon a h (Quotient.mk'' s) = mon a s.val := by
  let e := Finsupp.equivFunOnFinite.symm a
  change MvPolynomial.eval (fun i => s.val i) (MvPolynomial.monomial e 1) = _
  rw [MvPolynomial.eval_monomial,one_mul,
    Finsupp.prod_fintype e (fun i n => (s.val i)^n) (fun _ => pow_zero _)]
  rfl

theorem mon_continuous (a : Row) : Continuous (mon a) := by
  unfold mon
  exact continuous_finsetProd _ fun i _ => (PiLp.continuous_apply 2 _ i).pow _

theorem lensMon_measurable {k : ℕ} [NeZero k] (a : Row) (h : k ∣ weight a) :
    Measurable (lensMon a h) := by
  apply measurable_from_quotient.mpr
  simpa only [Function.comp_def,lensMon_mk] using
    ((mon_continuous a).comp continuous_subtypeVal).measurable

/-- Raw quotient measure: division by the orbifold order is not built into
the angular harmonics themselves. -/
theorem integral_lens (k : ℕ) (F : Lens k → ℂ) (hF : Measurable F) :
    (∫ x, F x ∂lensMeasure k) =
      ((k:ℂ)⁻¹) * ∫ s : SevenSphere, F (Quotient.mk'' s) ∂sphereAngular := by
  rw [lensMeasure,integral_smul_measure,integral_map measurable_quotient_mk''.aemeasurable
    hF.aestronglyMeasurable,ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast]

def moment (a : Row) : ℝ := 6 * multiFact a / (weight a+3).factorial

theorem lens_raw_overlap {k : ℕ} [NeZero k] (a b : Row) (ha : k ∣ weight a)
    (hb : k ∣ weight b) :
    (∫ x, lensMon a ha x * conj (lensMon b hb x) ∂lensMeasure k) =
      if a=b then ((unitLensVolume k * moment a : ℝ):ℂ) else 0 := by
  rw [integral_lens k (fun x => lensMon a ha x * conj (lensMon b hb x)) ((lensMon_measurable a ha).mul
    (Complex.continuous_conj.measurable.comp (lensMon_measurable b hb)))]
  simp_rw [lensMon_mk]
  change ((k:ℂ)⁻¹) * (∫ s : SevenSphere, overlap a b s ∂sphereAngular) = _
  rw [sphere_overlap]
  split_ifs with h
  · rw [unitLensVolume_eq k (NeZero.pos k),moment];push_cast;ring
  · ring

theorem volume_pos (k : ℕ) [NeZero k] : 0 < unitLensVolume k := by
  rw [unitLensVolume_eq k (NeZero.pos k)]
  have hk : (0:ℝ)<k := Nat.cast_pos.mpr (NeZero.pos k)
  positivity

/-- Normalize exactly the same round quotient measure to a probability. -/
def lensProbability (k : ℕ) : Measure (Lens k) := ((lensMeasure k) univ)⁻¹ • lensMeasure k

instance probability_univ (k : ℕ) [NeZero k] : IsProbabilityMeasure (lensProbability k) := by
  have hv : 0 < ((lensMeasure k) univ).toReal := volume_pos k
  obtain ⟨hl,hu⟩ := ENNReal.toReal_pos_iff.mp hv
  refine ⟨?_⟩
  rw [lensProbability,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hl.ne' hu.ne]

theorem probability_overlap {k : ℕ} [NeZero k] (a b : Row) (ha : k ∣ weight a)
    (hb : k ∣ weight b) :
    (∫ x, lensMon a ha x * conj (lensMon b hb x) ∂lensProbability k) =
      if a=b then (moment a : ℂ) else 0 := by
  rw [lensProbability,integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,
    Complex.ofReal_inv,lens_raw_overlap]
  change (unitLensVolume k : ℂ)⁻¹ * _ = _
  have hn : (unitLensVolume k : ℂ) ≠ 0 := by exact_mod_cast (volume_pos k).ne'
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem multiFact_pos (a : Row) : 0 < multiFact a := by
  unfold multiFact; exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem moment_pos (a : Row) : 0 < moment a := by
  unfold moment; exact div_pos (mul_pos (by norm_num) (multiFact_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

def normFactor (a : Row) : ℝ := (Real.sqrt (moment a))⁻¹

theorem normFactor_sq (a : Row) : normFactor a ^ 2 * moment a = 1 := by
  rw [normFactor,inv_pow,Real.sq_sqrt (moment_pos _).le,inv_mul_cancel₀ (moment_pos _).ne']

def normalizedMon {k : ℕ} [NeZero k] (a : Row) (h : k ∣ weight a) (x : Lens k) : ℂ :=
  normFactor a * lensMon a h x

/-- Orthonormality on the genuine probability-measured quotient, in all
degrees at once, including the constant mode. -/
theorem normalized_orthonormal {k : ℕ} [NeZero k] (a b : Row) (ha : k ∣ weight a)
    (hb : k ∣ weight b) :
    (∫ x, normalizedMon a ha x * conj (normalizedMon b hb x) ∂lensProbability k) =
      if a=b then 1 else 0 := by
  have eqv (x : Lens k) : normalizedMon a ha x * conj (normalizedMon b hb x) =
      ((normFactor a * normFactor b : ℝ) : ℂ) * (lensMon a ha x * conj (lensMon b hb x)) := by
    simp only [normalizedMon,map_mul,Complex.conj_ofReal,Complex.ofReal_mul];ring
  simp_rw [eqv]
  rw [integral_const_mul,probability_overlap]
  split_ifs with hab
  · subst b;norm_cast
    simpa only [sq] using normFactor_sq a
  · ring

theorem weight_add (a b : Row) : weight (a+b)=weight a+weight b := by
  simp [weight,Pi.add_apply,Finset.sum_add_distrib]

theorem level_add {k : ℕ} {a b : Row} (ha : k ∣ weight a) (hb : k ∣ weight b) :
    k ∣ weight (a+b) := by rw [weight_add];exact dvd_add ha hb

theorem lensMon_product {k : ℕ} [NeZero k] (a b : Row) (ha : k ∣ weight a) (hb : k ∣ weight b)
    (x : Lens k) : lensMon a ha x * lensMon b hb x = lensMon (a+b) (level_add ha hb) x := by
  induction x using Quotient.inductionOn with | _ s =>
  simp only [lensMon_mk,mon,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

/-- The normalized triple angular coefficient. -/
def extremalCoefficient (a b : Row) : ℝ := Real.sqrt (moment (a+b) / (moment a * moment b))

theorem coefficient_normalization (a b : Row) :
    extremalCoefficient a b * normFactor (a+b) = normFactor a * normFactor b := by
  rw [extremalCoefficient, Real.sqrt_div (moment_pos _).le,Real.sqrt_mul (moment_pos _).le]
  unfold normFactor
  have hs (u : Row) : Real.sqrt (moment u) ≠ 0 := (Real.sqrt_pos.mpr (moment_pos u)).ne'
  field_simp [hs a, hs b, hs (a+b)]

theorem coefficient_factorials (a b : Row) :
    extremalCoefficient a b = Real.sqrt
      (((weight a+3).factorial:ℝ) * (weight b+3).factorial * multiFact (a+b) /
        (6 * (weight a+weight b+3).factorial * multiFact a * multiFact b)) := by
  unfold extremalCoefficient moment
  rw [weight_add]
  congr 1
  have h (d : ℕ) : (d.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hf (u : Row) := (multiFact_pos u).ne'
  field_simp

theorem normalized_product {k : ℕ} [NeZero k] (a b : Row) (ha : k ∣ weight a)
    (hb : k ∣ weight b) (x : Lens k) :
    normalizedMon a ha x * normalizedMon b hb x =
      (extremalCoefficient a b : ℂ) * normalizedMon (a+b) (level_add ha hb) x := by
  unfold normalizedMon
  calc
    _ = ((normFactor a * normFactor b : ℝ):ℂ) * (lensMon a ha x * lensMon b hb x) := by push_cast;ring
    _ = _ := by rw [← coefficient_normalization,Complex.ofReal_mul,lensMon_product];ring

/-- Full holomorphic extremal angular selection and magnitude, not just
degree conservation. No Lagrangian cubic coupling or CFT OPE is assumed. -/
theorem normalized_extremal_triple {k : ℕ} [NeZero k] (a b c : Row)
    (ha : k ∣ weight a) (hb : k ∣ weight b) (hc : k ∣ weight c) :
    (∫ x, normalizedMon a ha x * normalizedMon b hb x * conj (normalizedMon c hc x)
      ∂lensProbability k) = if a+b=c then (extremalCoefficient a b : ℂ) else 0 := by
  simp_rw [normalized_product a b ha hb, mul_assoc]
  rw [integral_const_mul,normalized_orthonormal]
  split_ifs <;> ring


end
end AdS4CFT3.HarmonicNorm
#print axioms AdS4CFT3.HarmonicNorm.sphere_overlap
#print axioms AdS4CFT3.HarmonicNorm.lens_raw_overlap
#print axioms AdS4CFT3.HarmonicNorm.normalized_orthonormal
#print axioms AdS4CFT3.HarmonicNorm.normalized_extremal_triple
#print axioms AdS4CFT3.HarmonicNorm.coefficient_factorials

namespace AdS4CFT3.HarmonicNorm
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
open Gravity
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))
theorem probability_pullback (k : ℕ) [NeZero k] (F : Lens k → ℂ) (hF : Measurable F) :
    (∫ x, F x ∂lensProbability k) =
      (3 / (Real.pi:ℂ)^4) * ∫ s : SevenSphere, F (Quotient.mk'' s) ∂sphereAngular := by
  rw [lensProbability,integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,
    Complex.ofReal_inv,integral_lens k F hF]
  change (unitLensVolume k : ℂ)⁻¹ * _ = _
  rw [unitLensVolume_eq k (NeZero.pos k)]
  have hk : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast;field_simp

theorem mon_add (a b : Row) (x : Transverse) : mon (a+b) x = mon a x * mon b x := by
  simp [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mon_scale (a : Row) (t : ℂ) (x : Transverse) :
    mon a (t • x) = t^(weight a) * mon a x := by
  simp [mon, weight, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

def Allowed (k : ℕ) (a b : Row) : Prop := (k:ℤ) ∣ (weight a:ℤ) - weight b

def mixedMon {k : ℕ} [NeZero k] (a b : Row) (h : Allowed k a b) : Lens k → ℂ :=
  Quotient.lift (overlap a b) (by
    rintro x y ⟨g,hg⟩;rw [← hg]
    change mon a ((g.val:ℂ) • y.val) * conj (mon b ((g.val:ℂ) • y.val)) =
      mon a y.val * conj (mon b y.val)
    rw [mon_scale,mon_scale,map_mul]
    have hp := (phase_pair g.val (weight a) (weight b)).trans
      ((ABJM.residual_int_character_iff k _).mpr h g)
    linear_combination mon a y.val * conj (mon b y.val) * hp)

@[simp] theorem mixedMon_mk {k : ℕ} [NeZero k] (a b : Row) (h : Allowed k a b) (s : SevenSphere) :
    mixedMon a b h (Quotient.mk'' s) = overlap a b s := rfl

theorem mixedMon_measurable {k : ℕ} [NeZero k] (a b : Row) (h : Allowed k a b) :
    Measurable (mixedMon a b h) := by
  apply measurable_from_quotient.mpr
  change Measurable (fun s : SevenSphere => mon a s.val * conj (mon b s.val))
  exact (((mon_continuous a).comp continuous_subtypeVal).mul
    (Complex.continuous_conj.comp ((mon_continuous b).comp continuous_subtypeVal))).measurable

def sphereMean (F : SevenSphere → ℂ) : ℂ := (3 / (Real.pi:ℂ)^4) * ∫ s, F s ∂sphereAngular

def gramEntry (a b c d : Row) : ℂ := if a+d=b+c then (moment (a+d) : ℂ) else 0

theorem overlap_pair (a b c d : Row) (s : SevenSphere) :
    overlap a b s * conj (overlap c d s) = overlap (a+d) (b+c) s := by
  simp only [overlap,mon_add,map_mul,RCLike.conj_conj]; ring

theorem sphere_gram (a b c d : Row) :
    sphereMean (fun s => overlap a b s * conj (overlap c d s)) = gramEntry a b c d := by
  unfold sphereMean gramEntry
  simp_rw [overlap_pair]
  rw [sphere_overlap]; split_ifs
  · unfold moment; push_cast; have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp;ring
  · simp

/-- Exact complex moment for *all* surviving signed monomials, including
those neither holomorphic nor individually harmonic. -/
theorem mixed_gram {k : ℕ} [NeZero k] (a b c d : Row) (hab : Allowed k a b) (hcd : Allowed k c d) :
    (∫ x, mixedMon a b hab x * conj (mixedMon c d hcd x) ∂lensProbability k) =
      if a+d=b+c then (moment (a+d) : ℂ) else 0 := by
  rw [probability_pullback k (fun x => mixedMon a b hab x * conj (mixedMon c d hcd x))
    ((mixedMon_measurable a b hab).mul (Complex.continuous_conj.measurable.comp
      (mixedMon_measurable c d hcd)))]
  simp only [mixedMon_mk]
  exact sphere_gram a b c d

local instance mixed_sphere_finite : IsFiniteMeasure sphereAngular :=
  inferInstanceAs (IsFiniteMeasure ((volume:Measure Transverse).toSphere))

theorem overlap_continuous (a b : Row) : Continuous (overlap a b) :=
  ((mon_continuous a).comp continuous_subtypeVal).mul
    (Complex.continuous_conj.comp ((mon_continuous b).comp continuous_subtypeVal))

theorem sphereMean_sum {I : Type*} (S : Finset I) (F : I → SevenSphere → ℂ)
    (h : ∀ i ∈ S, Continuous (F i)) :
    sphereMean (fun s => ∑ i ∈ S, F i s) = ∑ i ∈ S, sphereMean (F i) := by
  unfold sphereMean
  rw [integral_finsetSum S (fun i hi => (h i hi).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),Finset.mul_sum]

theorem sphereMean_smul (r : ℂ) (F : SevenSphere → ℂ) :
    sphereMean (fun s => r * F s) = r * sphereMean F := by
  rw [sphereMean,sphereMean,integral_const_mul]; ring

/-- No harmonic or level assumptions are required in the ambient moment
identity. All cancellations in a trace-free projection are kept. -/
theorem finite_gram {I J : Type*} (S : Finset I) (T : Finset J)
    (a b : I → Row) (c d : J → Row) (v : I → ℂ) (w : J → ℂ) :
    sphereMean (fun s => (∑ i ∈ S, v i * overlap (a i) (b i) s) *
      conj (∑ j ∈ T, w j * overlap (c j) (d j) s)) =
      ∑ i ∈ S, ∑ j ∈ T, (v i * conj (w j)) * gramEntry (a i) (b i) (c j) (d j) := by
  let F (i : I) (j : J) (s : SevenSphere) := (v i * conj (w j)) *
    (overlap (a i) (b i) s * conj (overlap (c j) (d j) s))
  have hF (i : I) (j : J) : Continuous (F i j) := continuous_const.mul
    ((overlap_continuous _ _).mul (Complex.continuous_conj.comp (overlap_continuous _ _)))
  have he (s : SevenSphere) : (∑ i ∈ S, v i * overlap (a i) (b i) s) *
      conj (∑ j ∈ T, w j * overlap (c j) (d j) s) =
      ∑ i ∈ S, ∑ j ∈ T, F i j s := by
    simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;unfold F;ring
  simp_rw [he]
  rw [sphereMean_sum S (fun i s => ∑ j ∈ T, F i j s)
    (fun i _ => continuous_finsetSum T fun j _ => hF i j)]
  apply Finset.sum_congr rfl;intro i hi
  rw [sphereMean_sum T (F i) (fun j _ => hF i j)]
  apply Finset.sum_congr rfl;intro j hj
  exact (sphereMean_smul (v i * conj (w j)) _).trans (congrArg ((v i * conj (w j)) * ·)
    (sphere_gram (a i) (b i) (c j) (d j)))

abbrev MixedExp := ABJM.MixedIndex →₀ ℕ
def leftExp (e : MixedExp) : Row := fun i => e (.inl i)
def rightExp (e : MixedExp) : Row := fun i => e (.inr i)

theorem mixedEval_expand (p : ABJM.MixedPolynomial) (s : SevenSphere) :
    ABJM.mixedEval (fun i => s.val i) p =
      ∑ e ∈ p.support, p.coeff e * overlap (leftExp e) (rightExp e) s := by
  unfold ABJM.mixedEval
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl;intro e he
  rw [Fintype.prod_sum_type]
  simp [overlap,mon,leftExp,rightExp]

theorem mixedRestriction_measurable {k a b : ℕ} (u : ABJM.invariantBiforms k a b) :
    Measurable (ABJM.mixedLensRestriction k a b u) := by
  apply measurable_from_quotient.mpr
  change Measurable (fun s : SevenSphere => ABJM.mixedEval (fun i => s.val i) u.val.val.val)
  simp_rw [mixedEval_expand]
  exact (continuous_finsetSum _ fun e _ => continuous_const.mul (overlap_continuous _ _)).measurable

/-- Explicit Gram matrix for every actual descended trace-free mixed
harmonic: polynomial coefficients and factorial moments alone suffice. -/
theorem harmonic_gram {k : ℕ} [NeZero k] {a b c d : ℕ}
    (p : ABJM.invariantBiforms k a b) (q : ABJM.invariantBiforms k c d) :
    (∫ x, ABJM.mixedLensRestriction k a b p x * conj (ABJM.mixedLensRestriction k c d q x)
      ∂lensProbability k) =
      ∑ e ∈ p.val.val.val.support, ∑ f ∈ q.val.val.val.support,
        (p.val.val.val.coeff e * conj (q.val.val.val.coeff f)) *
          gramEntry (leftExp e) (rightExp e) (leftExp f) (rightExp f) := by
  rw [probability_pullback k (fun x => ABJM.mixedLensRestriction k a b p x *
    conj (ABJM.mixedLensRestriction k c d q x)) ((mixedRestriction_measurable p).mul
      (Complex.continuous_conj.measurable.comp (mixedRestriction_measurable q)))]
  change sphereMean (fun s : SevenSphere => ABJM.mixedEval (fun i => s.val i) p.val.val.val *
    conj (ABJM.mixedEval (fun i => s.val i) q.val.val.val)) = _
  simp_rw [mixedEval_expand]
  exact finite_gram _ _ leftExp rightExp leftExp rightExp _ _

def atom (i : Fin 4) : Row := fun u => if u=i then 1 else 0

theorem weight_atom (i : Fin 4) : weight (atom i) = 1 := by simp [weight,atom]
theorem atom_allowed (k : ℕ) (i j : Fin 4) : Allowed k (atom i) (atom j) := by
  simp [Allowed,weight_atom]
theorem mon_atom (i : Fin 4) (x : Transverse) : mon (atom i) x = x i := by
  rw [mon,Finset.prod_eq_single i]
  · simp [atom]
  · intro j _ h; simp [atom,h]
  · simp

theorem atom_injective : Function.Injective atom := by
  intro i j h;by_contra hij
  have he := congrFun h i
  simp [atom,hij] at he

theorem atom_pair_eq (i j l m : Fin 4) :
    atom i + atom m = atom j + atom l ↔ (i=j ∧ m=l) ∨ (i=l ∧ m=j) := by
  constructor
  · intro h
    by_cases h₁ : i=j
    · subst j;exact Or.inl ⟨rfl,atom_injective (add_left_cancel h)⟩
    · by_cases h₂ : i=l
      · subst l; rw [add_comm (atom j)] at h; exact Or.inr ⟨rfl,atom_injective (add_left_cancel h)⟩
      · have he := congrFun h i; simp [atom,Pi.add_apply,h₁,h₂] at he
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact add_comm _ _

theorem multiFact_atom_pair (i j : Fin 4) : multiFact (atom i + atom j) = if i=j then 2 else 1 := by
  by_cases h : i=j
  · subst j
    have he (u : Fin 4) : (((atom i + atom i) u).factorial:ℝ) = if u=i then 2 else 1 := by
      by_cases hu : u=i <;> simp [Pi.add_apply,atom,hu]
    simp only [multiFact,he]; simp
  · have he (u : Fin 4) : (((atom i + atom j) u).factorial:ℝ) = 1 := by
      by_cases hi : u=i <;> by_cases hj : u=j <;> simp_all [Pi.add_apply,atom]
    simp only [multiFact,he];simp [h]

theorem moment_atom_pair (i j : Fin 4) :
    moment (atom i + atom j) = (if i=j then 2 else 1)/20 := by
  rw [moment,multiFact_atom_pair,weight_add,weight_atom,weight_atom]
  split_ifs <;> norm_num [Nat.factorial]

/-- Polarized fourth coordinate moment; the coincident-index case contributes
both Wick-type contractions, not only one. -/
theorem gram_atoms (i j l m : Fin 4) :
    gramEntry (atom i) (atom j) (atom l) (atom m) =
      ((if i=j ∧ m=l then 1 else 0)+(if i=l ∧ m=j then 1 else 0))/20 := by
  simp only [gramEntry,moment_atom_pair,atom_pair_eq]
  by_cases h : i=j ∧ m=l
  · obtain ⟨rfl,rfl⟩ := h
    by_cases hm : i=m <;> simp_all <;> norm_num
  · by_cases h' : i=l ∧ m=j
    · obtain ⟨rfl,rfl⟩ := h'
      have hne : i≠m := by aesop
      simp [hne,Ne.symm hne]
    · simp [h,h']

abbrev Pair := Fin 4 × Fin 4

/-- The singlet contraction and the adjoint Hilbert–Schmidt contraction
with the same angular normalization, including the traceful part. -/
theorem flavor_gram_sum (A B : ABJM.ColorMatrix 4) :
    (∑ u : Pair, ∑ v : Pair, (A u.1 u.2 * conj (B v.1 v.2)) *
      gramEntry (atom u.1) (atom u.2) (atom v.1) (atom v.2)) =
      (Matrix.trace A * conj (Matrix.trace B) + Matrix.trace (A * B.conjTranspose)) / 20 := by
  have he (i j l m : Fin 4) : (A i j * conj (B l m)) *
      gramEntry (atom i) (atom j) (atom l) (atom m) =
      ((if j=i then (if m=l then A i j * conj (B l m) else 0) else 0) +
        (if l=i then (if m=j then A i j * conj (B l m) else 0) else 0)) * (20:ℂ)⁻¹ := by
    rw [gram_atoms]
    simp only [eq_comm (a:=i) (b:=j),eq_comm (a:=i) (b:=l),ite_and,div_eq_mul_inv,
      ← mul_assoc,mul_add,mul_ite,mul_one,mul_zero]
  simp only [Fintype.sum_prod_type,he,← Finset.sum_mul,Finset.sum_add_distrib]
  rw [div_eq_mul_inv]
  congr 1
  have hs (i j : Fin 4) :
      (∑ l, ∑ m, if j=i then (if m=l then A i j * conj (B l m) else 0) else 0) =
      if j=i then A i j * conj (Matrix.trace B) else 0 := by
    by_cases h : j=i <;> simp [h,Matrix.trace,Finset.mul_sum]
  have ht (i j : Fin 4) :
      (∑ l, ∑ m, if l=i then (if m=j then A i j * conj (B l m) else 0) else 0) =
      A i j * conj (B i j) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ h; simp [h]
    · simp
  simp_rw [hs,ht]
  simp [Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]

theorem flavor_sphere (A : ABJM.ColorMatrix 4) (s : SevenSphere) :
    ABJM.mixedEval (fun i => s.val i) (ABJM.flavorPoly A) =
      ∑ u : Pair, A u.1 u.2 * overlap (atom u.1) (atom u.2) s := by
  rw [ABJM.flavorPoly_eval,Fintype.sum_prod_type]
  simp [overlap,mon_atom]

theorem flavor_angular_inner (A B : ABJM.ColorMatrix 4) :
    sphereMean (fun s : SevenSphere => ABJM.mixedEval (fun i => s.val i) (ABJM.flavorPoly A) *
      conj (ABJM.mixedEval (fun i => s.val i) (ABJM.flavorPoly B))) =
      (Matrix.trace A * conj (Matrix.trace B) + Matrix.trace (A * B.conjTranspose))/20 := by
  simp_rw [flavor_sphere]
  rw [finite_gram, flavor_gram_sum]

/-- Each of the 15 neutral quadratic modes has the traceless coefficient
matrix furnished by the ABJM gauge-invariant meson realization. Its actual
lens inner product is exactly the Hilbert–Schmidt product divided by 20. -/
theorem traceless_meson_angular_inner {k : ℕ} [NeZero k] (p q : ABJM.invariantBiforms k 1 1)
    (A B : ABJM.ColorMatrix 4) (hA : ABJM.flavorPoly A = p.val.val.val)
    (hB : ABJM.flavorPoly B = q.val.val.val) :
    (∫ x, ABJM.mixedLensRestriction k 1 1 p x * conj (ABJM.mixedLensRestriction k 1 1 q x)
       ∂lensProbability k) = Matrix.trace (A * B.conjTranspose)/20 := by
  rw [probability_pullback k (fun x => ABJM.mixedLensRestriction k 1 1 p x *
    conj (ABJM.mixedLensRestriction k 1 1 q x)) ((mixedRestriction_measurable p).mul
      (Complex.continuous_conj.measurable.comp (mixedRestriction_measurable q)))]
  change sphereMean (fun s : SevenSphere => ABJM.mixedEval (fun i => s.val i) p.val.val.val *
    conj (ABJM.mixedEval (fun i => s.val i) q.val.val.val)) = _
  have ht : Matrix.trace A = 0 := by
    apply MvPolynomial.C_injective (σ:=ABJM.MixedIndex)
    rw [← ABJM.flavor_trace_contraction,hA,map_zero]
    exact p.val.property
  rw [← hA,← hB,flavor_angular_inner,ht,zero_mul,zero_add]


end
end AdS4CFT3.HarmonicNorm
#print axioms AdS4CFT3.HarmonicNorm.harmonic_gram
#print axioms AdS4CFT3.HarmonicNorm.flavor_angular_inner
#print axioms AdS4CFT3.HarmonicNorm.traceless_meson_angular_inner

namespace AdS4CFT3.HarmonicNorm
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
open Gravity

/-- Occupation numbers of coordinate slots in a balanced moment. -/
def occupation {n : ℕ} {ι : Type*} [DecidableEq ι] (I : Fin n → ι) : ι → ℕ := fun j => Fintype.card {i // I i = j}
abbrev Match {n : ℕ} {ι : Type*} (I J : Fin n → ι) := {g : Equiv.Perm (Fin n) // J ∘ g = I}

theorem weight_occupation {n : ℕ} (I : Fin n → Fin 4) : weight (occupation I) = n := by
  simpa [weight,occupation,Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv I)

theorem mon_occupation {n : ℕ} (I : Fin n → Fin 4) (x : Transverse) :
    mon (occupation I) x = ∏ i, x (I i) := by
  simpa [mon,occupation,Fintype.card_subtype] using Finset.prod_fiberwise' Finset.univ I (fun j => x j)

theorem match_exists_iff {n : ℕ} {ι : Type*} [DecidableEq ι] (I J : Fin n → ι) :
    Nonempty (Match I J) ↔ occupation I = occupation J := by
  constructor
  · rintro ⟨⟨g,h⟩⟩;funext j
    exact Fintype.card_congr (Equiv.subtypeEquiv g (fun a => by
      change (I a=j) ↔ (J (g a)=j);rw [← congrFun h a];rfl))
  · intro h
    let e (j : ι) : {a // I a=j} ≃ {b // J b=j} := Fintype.equivOfCardEq (congrFun h j)
    exact ⟨⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩⟩

def matchCoset {n : ℕ} {ι : Type*} {I J : Fin n → ι} (t : Match I J) : Match I J ≃ Match I I := by
  have hf (i : Fin n) : J (t.val i) = I i := congrFun t.property i
  have hb (i : Fin n) : I (t.val.symm i) = J i := by rw [← hf,t.val.apply_symm_apply]
  refine {toFun := fun g => ⟨g.val.trans t.val.symm,funext fun i => (hb _).trans (congrFun g.property i)⟩
          invFun := fun g => ⟨g.val.trans t.val,funext fun i => (hf _).trans (congrFun g.property i)⟩
          left_inv := ?_, right_inv := ?_}
  · intro g;apply Subtype.ext;ext i;simp
  · intro g;apply Subtype.ext;ext i;simp

theorem matching_count {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (I J : Fin n → ι) :
    Fintype.card (Match I J) =
      if occupation I=occupation J then ∏ j, (occupation I j).factorial else 0 := by
  split_ifs with h
  · obtain ⟨t⟩ := (match_exists_iff I J).2 h
    rw [Fintype.card_congr (matchCoset t)]
    exact DomMulAct.stabilizer_card I
  · apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun g => h ((match_exists_iff I J).mp ⟨g⟩)⟩

/-- Every balanced coordinate moment of the unit lens is the number of
permitted pairings divided by 4·5·...·(n+3). This includes coincident
indices and n=0 without any freeness/genericity assumption on the slots. -/
theorem all_order_coordinate_pairing {n k : ℕ} [NeZero k] (I J : Fin n → Fin 4) :
    (∫ x, ∏ r, mixedMon (atom (I r)) (atom (J r)) (atom_allowed k _ _) x ∂lensProbability k) =
      (6:ℂ) / (n+3).factorial * Fintype.card (Match I J) := by
  have hm : Measurable (fun x => ∏ r, mixedMon (atom (I r)) (atom (J r)) (atom_allowed k _ _) x) :=
    Finset.measurable_prod _ fun r _ => mixedMon_measurable _ _ _
  rw [probability_pullback k _ hm]
  have he (s : SevenSphere) : (∏ r, mixedMon (atom (I r)) (atom (J r))
      (atom_allowed k _ _) (Quotient.mk'' s)) = overlap (occupation I) (occupation J) s := by
    simp [overlap,mon_atom,mon_occupation,Finset.prod_mul_distrib]
  simp_rw [he]
  rw [sphere_overlap,matching_count]; split_ifs
  · rw [weight_occupation];push_cast [multiFact]
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp;ring
  · simp


end
end AdS4CFT3.HarmonicNorm
#print axioms AdS4CFT3.HarmonicNorm.all_order_coordinate_pairing
