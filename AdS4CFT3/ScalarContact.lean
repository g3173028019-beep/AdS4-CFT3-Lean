import AdS4CFT3.RieszFourier
import AdS4CFT3.ScalarUnitarity
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! # The scalar unitarity endpoint and its contact term

The representation-theoretic null descendant at Δ=1/2 is a statement at
separated insertions. The normalized two-point distribution G(x)=1/(4π|x|)
instead satisfies the exact identity −ΔG=δ₀. The identity is proved using
the canonical locally integrable kernel and its Fourier transform, not by
dropping a boundary term at the singular insertion.
-/

noncomputable section
namespace AdS4CFT3.CFT.Contact

open Real Set Filter MeasureTheory FourierTransform TemperedDistribution Laplacian Riesz
open scoped SchwartzMap FourierTransform

lemma halfCoefficient : coefficient (1/2) = π⁻¹ := by
  rw [coefficient,show (2*(1/2:ℝ)-3/2) = -(1/2:ℝ) by norm_num,
    show (3/2:ℝ)-1/2 = 1 by norm_num,Real.Gamma_one,Real.Gamma_one_half_eq,
    Real.rpow_neg Real.pi_pos.le,← Real.sqrt_eq_rpow]
  field_simp [Real.pi_pos.ne',(Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

/-- Normalization equivalent to the kernel 1/(4π|x|), with contact at zero. -/
def propagator : 𝓢'(E3,ℂ) :=
  (1/(4*(π:ℂ))) • distribution (s:=1/2) (by norm_num) (by norm_num)

theorem propagator_apply (f : 𝓢(E3,ℂ)) :
    propagator f = ∫ x : E3, ((4*π*‖x‖)⁻¹:ℝ) • f x := by
  change (1/(4*(π:ℂ))) * distribution (s:=1/2) (by norm_num) (by norm_num) f = _
  rw [distribution_apply,pair,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [power,show -(2*(1/2:ℝ)) = -1 by norm_num,Real.rpow_neg_one]
  simp [Complex.real_smul,div_eq_inv_mul,mul_assoc,mul_comm,mul_left_comm]

theorem fourier_propagator : 𝓕 propagator =
    (1/(4*(π:ℂ)^2)) • distribution (s:=1) (by norm_num) (by norm_num) := by
  rw [propagator,fourier_smul,fourier_distribution,halfCoefficient]
  simp only [show (3/2:ℝ)-1/2 = 1 by norm_num]
  ext f
  change (1/(4*(π:ℂ))) * (π⁻¹ • distribution (s:=1) (by norm_num) (by norm_num) f) =
    (1/(4*(π:ℂ)^2)) * distribution (s:=1) (by norm_num) (by norm_num) f
  rw [Complex.real_smul,Complex.ofReal_inv]
  field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_pos.ne']


lemma normSq_power_one :
    TemperedDistribution.smulLeftCLM ℂ (fun x : E3 => ((‖x‖^2:ℝ):ℂ))
        (distribution (s:=1) (by norm_num) (by norm_num)) = volume.toTemperedDistribution := by
  ext f
  rw [smulLeftCLM_apply_apply,distribution_apply,pair]
  change _ = ∫ x, f x
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:E3)] with x hx
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),power,
    show -(2*(1:ℝ)) = -(2:ℝ) by ring,Real.rpow_neg (norm_nonneg _),Real.rpow_two,
    Complex.real_smul,smul_eq_mul,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'

/-- The full weak field equation including the contact term at the coincident
    insertion. The sign is for the positive Euclidean operator −Δ. -/
theorem negative_laplacian_propagator :
    -(Δ propagator) = TemperedDistribution.delta (0:E3) := by
  rw [laplacian_eq_fourierMultiplierCLM,fourierMultiplierCLM_apply,fourier_propagator,
    map_smul,normSq_power_one,← fourier_delta_zero,fourierInv_smul,fourierInv_fourier_eq]
  ext f
  change -((-(2*π)^2:ℝ) • ((1/(4*(π:ℂ)^2))*f 0)) = f 0
  rw [Complex.real_smul]
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_pos.ne']

  norm_num

/-- A source avoiding the origin has no contact term. This is *not* a global
    vanishing of the distributional Laplacian. -/
theorem harmonic_on_tests_vanishing_at_insertion (f : 𝓢(E3,ℂ)) (hf : f 0=0) :
    propagator (Δ f) = 0 := by
  have h := congrArg (fun D : 𝓢'(E3,ℂ) => D f) negative_laplacian_propagator
  change -((Δ propagator) f) = f 0 at h
  simpa [laplacian_apply_apply,hf] using h

/-- At saturation the abstract trace descendant is null, while the canonical
    unit-strength Green kernel has a *nonzero* contact term. This is a joint
    kinematic result, not an axiom identifying an arbitrary QFT's correlator. -/
theorem shortening_with_contact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Radial.Action H} {v : H} (hv : v≠0) (h : Radial.ScalarPrimary A v (1/2)) :
    Radial.lapDesc A v = 0 ∧ -(Δ propagator) = TemperedDistribution.delta (0:E3) := by
  exact ⟨(Radial.shortening_iff h hv (by norm_num)).mpr rfl, negative_laplacian_propagator⟩

end AdS4CFT3.CFT.Contact
