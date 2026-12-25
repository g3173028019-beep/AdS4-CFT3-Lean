import AdS4CFT3.Maxwell
import AdS4CFT3.RieszFourier
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! # Momentum-space current dictionary: Euclidean Maxwell versus the conserved tensor

We fix the canonical distributional completion of the usual separated
spin-one kernel by differentiating the locally integrable |x|⁻². Its transform
has the negative sign of a twice-differentiated Euclidean kernel; the outward
Maxwell flux has the opposite sign. Angular momentum k=2πξ is distinguished
from Mathlib's Fourier variable ξ.
-/
noncomputable section
namespace AdS4CFT3.CFT.Current
open Riesz Spin Real Set Filter MeasureTheory FourierTransform TemperedDistribution Laplacian LineDeriv
open scoped SchwartzMap FourierTransform Topology

abbrev base := distribution (s:=1) (by norm_num) (by norm_num)
abbrev dual := distribution (s:=1/2) (by norm_num) (by norm_num)

def axis (i : Fin 3) : E3 := EuclideanSpace.single i 1
def coord (i : Fin 3) (ξ : E3) : ℂ := (inner ℝ ξ (axis i):ℝ)
def sqNorm (ξ : E3) : ℂ := (‖ξ‖^2:ℝ)
def poly (i j : Fin 3) : E3→ℂ := (δ i j:ℂ) • sqNorm - coord j*coord i

lemma coord_apply (i : Fin 3) (ξ : E3) : coord i ξ=(ξ i :ℂ) := by
  simp [coord,axis,EuclideanSpace.inner_single_right]

lemma coord_growth (i : Fin 3) : (coord i).HasTemperateGrowth := by unfold coord; fun_prop
lemma sqNorm_growth : sqNorm.HasTemperateGrowth := by unfold sqNorm; fun_prop
lemma scalarSq_growth (i j : Fin 3) : ((δ i j:ℂ) • sqNorm).HasTemperateGrowth := by
  change (fun x : E3 => (δ i j:ℂ)*sqNorm x).HasTemperateGrowth
  exact Function.HasTemperateGrowth.mul (by fun_prop) sqNorm_growth

lemma poly_growth (i j : Fin 3) : (poly i j).HasTemperateGrowth :=
  (scalarSq_growth i j).sub ((coord_growth j).mul (coord_growth i))

lemma real_as_complex (r : ℝ) (D : 𝓢'(E3,ℂ)) : r • D = (r:ℂ) • D := by
  ext f
  exact (Complex.coe_smul r (D f)).symm

lemma coeff_one : coefficient 1=π := by
  rw [coefficient,show 2*(1:ℝ)-3/2=1/2 by norm_num,show 3/2-(1:ℝ)=1/2 by norm_num,
    ← Real.sqrt_eq_rpow,Real.Gamma_one_half_eq,Real.Gamma_one,div_one,
    Real.mul_self_sqrt Real.pi_pos.le]

lemma fourier_base : 𝓕 base=(π:ℂ) • dual := by
  rw [base,fourier_distribution,coeff_one,real_as_complex]
  simp only [show (3/2:ℝ)-1=1/2 by norm_num,dual]

/-- A choice of parity-even distribution including its contact prescription.
    A local term is not silently annihilated by this definition. -/
def current (i j : Fin 3) : 𝓢'(E3,ℂ) :=
  (1/4:ℂ) • ((δ i j:ℂ) • (Δ base) - ∂_{axis i} (∂_{axis j} base))

lemma fourier_lap (D : 𝓢'(E3,ℂ)) :
    𝓕 (Δ D) = (-(2*(π:ℂ))^2) • smulLeftCLM ℂ sqNorm (𝓕 D) := by
  rw [laplacian_eq_fourierMultiplierCLM,fourierMultiplierCLM_apply,real_as_complex,
    fourier_smul,fourier_fourierInv_eq]
  unfold sqNorm
  push_cast
  rfl

lemma fourier_hessian (D : 𝓢'(E3,ℂ)) (i j : Fin 3) :
    𝓕 (∂_{axis i} (∂_{axis j} D)) =
      (-(2*(π:ℂ))^2) • smulLeftCLM ℂ (coord j * coord i) (𝓕 D) := by
  rw [fourier_lineDerivOp_eq,fourier_lineDerivOp_eq,map_smul,← mul_smul]
  change _ • smulLeftCLM ℂ (coord i) (smulLeftCLM ℂ (coord j) (𝓕 D)) = _
  rw [smulLeftCLM_smulLeftCLM_apply (coord_growth j) (coord_growth i)]
  congr 1
  linear_combination (2*(π:ℂ))^2 * Complex.I_sq

theorem current_fourier_polynomial (i j : Fin 3) :
    𝓕 (current i j) = (-(π:ℂ)^3) • smulLeftCLM ℂ (poly i j) dual := by
  rw [current,fourier_smul,fourier_sub,fourier_smul,fourier_lap,fourier_hessian,fourier_base,map_smul,map_smul]
  rw [poly, smulLeftCLM_sub (scalarSq_growth i j) ((coord_growth j).mul (coord_growth i)), smulLeftCLM_smul sqNorm_growth]
  change _ = (-(π:ℂ)^3) • ((δ i j:ℂ) • smulLeftCLM ℂ sqNorm dual - smulLeftCLM ℂ (coord j * coord i) dual)
  module

/-- Fourier formula tested on *all* Schwartz functions, including across
    zero momentum. At a single point the totalized multiplier is immaterial. -/
theorem current_fourier (i j : Fin 3) (f : 𝓢(E3,ℂ)) :
    𝓕 (current i j) f = ∫ ξ : E3,
      (-π^3*‖ξ‖*(δ i j - ξ i*ξ j/‖ξ‖^2):ℝ) • f ξ := by
  rw [current_fourier_polynomial]
  change (-(π:ℂ)^3)*dual (SchwartzMap.smulLeftCLM ℂ (poly i j) f) = _
  rw [distribution_apply,pair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
  change (-(π:ℂ)^3) * (power (1/2) ξ • ((SchwartzMap.smulLeftCLM ℂ (poly i j) f) ξ)) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (poly_growth i j)]
  simp only [power,show -(2*(1/2:ℝ))= -1 by norm_num,Real.rpow_neg_one,poly,Pi.sub_apply,Pi.smul_apply,
    Pi.mul_apply,coord_apply,sqNorm,smul_eq_mul,Complex.real_smul]
  push_cast
  field_simp [show (‖ξ‖:ℂ)≠0 by exact_mod_cast (norm_pos_iff.mpr hξ).ne']

end AdS4CFT3.CFT.Current
