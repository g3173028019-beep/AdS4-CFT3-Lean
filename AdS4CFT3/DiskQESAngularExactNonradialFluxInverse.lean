import AdS4CFT3.DiskQESNonradialCurrentCubic
import AdS4CFT3.DiskQESAngularExactRadialFluxInverse

/-!
# Exact simultaneous radial/angular physical area-current inversion
Given both actual physical disk momentum components,
the exact square-root area equation can be inverted
simultaneously, below the true position-dependent
saturation ellipse:
δ=1−t²(Jr²/p+Ja²/w)>0.
The inverse uses the actual Jacobi weights p,w and the
same true nonlinear denominator sqrt δ. Its genuine
scaled gradient is t²(Jr²/p+Ja²/w)/δ. Thus a supplied
current satisfying the half-saturation bound gives a
solution-specific finite-slope estimate even nonradially.
Prescribed current divergence by itself is not sufficient:
the inverse slopes must have actual integrability/curl
compatibility to be derivatives of one physical graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def exactNonradialFluxQuad (t J_r J_a : ℝ):ℝ:=
  J_r^2/radialWeight t+J_a^2/angularWeight t

def exactNonradialFluxGap (t J_r J_a : ℝ):ℝ:=
  1-t^2*exactNonradialFluxQuad t J_r J_a

def exactNonradialInverseRadial (t J_r J_a : ℝ):ℝ:=
  J_r/(radialWeight t*sqrt (exactNonradialFluxGap t J_r J_a))

def exactNonradialInverseAngular (t J_r J_a : ℝ):ℝ:=
  J_a/(angularWeight t*sqrt (exactNonradialFluxGap t J_r J_a))

theorem exact_nonradial_flux_quad_nonneg {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (J_r J_a : ℝ):
    0≤exactNonradialFluxQuad t J_r J_a:=by
  unfold exactNonradialFluxQuad
  exact add_nonneg (div_nonneg (sq_nonneg _) (div_pos (ang_pos T) (sq_pos_of_pos T.1)).le)
    (div_nonneg (sq_nonneg _) (one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le)

theorem exact_nonradial_inverse_physical_energy {t J_r J_a : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (D : 0<exactNonradialFluxGap t J_r J_a):
    radialWeight t*(exactNonradialInverseRadial t J_r J_a)^2+
      angularWeight t*(exactNonradialInverseAngular t J_r J_a)^2=
      exactNonradialFluxQuad t J_r J_a/exactNonradialFluxGap t J_r J_a := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  unfold exactNonradialInverseRadial exactNonradialInverseAngular exactNonradialFluxQuad
  rw [div_pow,div_pow,mul_pow,mul_pow,sq_sqrt D.le]
  field_simp [P.ne',W.ne',D.ne'] <;>ring

theorem actual_nonradial_gram_root_weight_pair {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (r a : ℝ):
    gramRoot t r a=sqrt (1+t^2*(radialWeight t*r^2+angularWeight t*a^2)) := by
  unfold gramRoot K radialWeight angularWeight
  congr 1
  field_simp [T.1.ne',(ang_pos T).ne'] <;>ring

theorem exact_nonradial_inverse_gram_root {t J_r J_a : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (D : 0<exactNonradialFluxGap t J_r J_a):
    gramRoot t (exactNonradialInverseRadial t J_r J_a) (exactNonradialInverseAngular t J_r J_a)=
      (sqrt (exactNonradialFluxGap t J_r J_a))⁻¹ := by
  rw [actual_nonradial_gram_root_weight_pair T,exact_nonradial_inverse_physical_energy T D]
  let Q:=exactNonradialFluxQuad t J_r J_a
  let δ:=exactNonradialFluxGap t J_r J_a
  have E:δ=1-t^2*Q:=rfl
  have Z:δ≠0:=D.ne'
  have L:1+t^2*(Q/δ)=δ⁻¹:=by
    field_simp [Z]
    linarith only [E]
  change sqrt (1+t^2*(Q/δ))=(sqrt δ)⁻¹
  rw [L,sqrt_inv]

theorem exact_nonradial_radial_momentum_inverse {t J_r J_a : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (D : 0<exactNonradialFluxGap t J_r J_a):
    radialMomentum t (exactNonradialInverseRadial t J_r J_a) (exactNonradialInverseAngular t J_r J_a)=J_r := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  unfold radialMomentum
  rw [exact_nonradial_inverse_gram_root T D]
  unfold exactNonradialInverseRadial
  field_simp [P.ne',(sqrt_pos.mpr D).ne'] <;>ring

theorem exact_nonradial_angular_momentum_inverse {t J_r J_a : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (D : 0<exactNonradialFluxGap t J_r J_a):
    angularMomentum t (exactNonradialInverseRadial t J_r J_a) (exactNonradialInverseAngular t J_r J_a)=J_a := by
  have P:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
  unfold angularMomentum
  rw [exact_nonradial_inverse_gram_root T D]
  unfold exactNonradialInverseAngular
  field_simp [P.ne',(sqrt_pos.mpr D).ne'] <;>ring

theorem exact_nonradial_inverse_scaled_slope_half_saturation {t J_r J_a : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (D : t^2*exactNonradialFluxQuad t J_r J_a≤1/2):
    exactNonradialFluxGap t J_r J_a≥1/2 ∧
      t^2*(radialWeight t*(exactNonradialInverseRadial t J_r J_a)^2+
        angularWeight t*(exactNonradialInverseAngular t J_r J_a)^2)≤1 := by
  have E:1/2≤exactNonradialFluxGap t J_r J_a:=by unfold exactNonradialFluxGap;linarith only [D]
  have G:0<exactNonradialFluxGap t J_r J_a:=(by norm_num : (0:ℝ)<1/2).trans_le E
  refine ⟨E,?_⟩
  rw [exact_nonradial_inverse_physical_energy T G]
  rw [show t^2*(exactNonradialFluxQuad t J_r J_a/exactNonradialFluxGap t J_r J_a)=
    t^2*exactNonradialFluxQuad t J_r J_a/exactNonradialFluxGap t J_r J_a by ring]
  apply (div_le_iff₀ G).mpr
  rw [one_mul]
  exact D.trans E

#print axioms exact_nonradial_radial_momentum_inverse
#print axioms exact_nonradial_angular_momentum_inverse
#print axioms exact_nonradial_inverse_scaled_slope_half_saturation
end AdS4CFT3.DiskQES.Angular
