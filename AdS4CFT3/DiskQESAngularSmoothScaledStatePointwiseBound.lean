import AdS4CFT3.DiskQESAngularSmoothScaledStateForce

/-!
# Quantitative exact small-amplitude state-source correction
The true nonlinear source associated to a scaled compact
chart profile differs from its actual linear Jacobi
force by at most
ε² (|L| K+|C|)/2
at every physical interior point, where K is the
nonnegative base Gram excess and C the true base
linear-momentum/Gram-gradient contraction. This bound
uses the exact rationalized square-root denominator
and is not a formal Taylor truncation. It controls
the manufactured actual state source in a physical
small-amplitude regime.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_scaled_root_inverse_defect_bound {k : ℝ} (K0 : 0≤k) (eps : ℝ):
    0≤1-(sqrt (1+eps^2*k))⁻¹ ∧
      1-(sqrt (1+eps^2*k))⁻¹≤eps^2*k/2 := by
  let z:=sqrt (1+eps^2*k)
  have Z:0<z:=sqrt_pos.mpr (by positivity)
  have Z1:1≤z:=by
    unfold z
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have E:z^2=1+eps^2*k:=sq_sqrt (by positivity)
  have A:1-z⁻¹=eps^2*k/(z*(1+z)):=by
    field_simp [Z.ne',(show 0<1+z by positivity).ne']
    nlinarith only [E]
  have B:2≤z*(1+z):=by nlinarith only [Z1,mul_nonneg (sub_nonneg.mpr Z1) Z.le]
  change 0≤1-z⁻¹ ∧ 1-z⁻¹≤eps^2*k/2
  rw [A]
  exact ⟨div_nonneg (by positivity) (by positivity),
    div_le_div_of_nonneg_left (by positivity) (by norm_num) B⟩

theorem actual_scaled_source_correction_bound {k : ℝ} (K0 : 0≤k) (L C eps : ℝ):
    |L/sqrt (1+eps^2*k)-eps^2*C/(2*(sqrt (1+eps^2*k))^3)-L|≤
      eps^2*(|L| *k+|C|)/2 := by
  let z:=sqrt (1+eps^2*k)
  have Z:0<z:=sqrt_pos.mpr (by positivity)
  have Z1:1≤z:=by
    unfold z
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have A:=actual_scaled_root_inverse_defect_bound K0 eps
  change 0≤1-z⁻¹ ∧ 1-z⁻¹≤eps^2*k/2 at A
  have E:|L/z-L|=|L| *(1-z⁻¹):=by
    rw [show L/z-L=L*(-(1-z⁻¹)) by ring,abs_mul,abs_neg,abs_of_nonneg A.1]
  have B:|L/z-L|≤|L| *(eps^2*k/2):=by
    rw [E];exact mul_le_mul_of_nonneg_left A.2 (abs_nonneg _)
  have R:1≤z^3:=one_le_pow₀ Z1
  have C0:|eps^2*C/(2*z^3)|≤eps^2*|C|/2:=by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg eps),abs_of_pos (mul_pos (by norm_num) (pow_pos Z _))]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by norm_num)
      (by linarith only [R])
  change |L/z-eps^2*C/(2*z^3)-L|≤_
  rw [show L/z-eps^2*C/(2*z^3)-L=(L/z-L)-eps^2*C/(2*z^3) by ring]
  exact (abs_sub _ _).trans ((add_le_add B C0).trans_eq (by ring))

theorem smooth_scaled_compact_state_source_pointwise_error {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {eps : ℝ} (E : eps≠0) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    |smoothScaledCompactStateSource ψ eps x-smoothCompactLinearJacobiForce ψ x|≤
      eps^2*(|smoothCompactLinearJacobiForce ψ x| *graphNorm (compactChartGraph ψ) x.1 x.2+
        |smoothCompactGramDerivativeWork ψ x|)/2 := by
  rw [smooth_scaled_compact_state_source_exact C E X]
  exact actual_scaled_source_correction_bound (K_nonneg X _ _) _ _ _

#print axioms smooth_scaled_compact_state_source_pointwise_error
end AdS4CFT3.DiskQES.Angular
