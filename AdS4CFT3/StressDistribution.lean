import AdS4CFT3.CurrentDictionary

/-! # Parity-even CFT₃ stress two-point distribution

Dᵢⱼ=δᵢⱼ∆−∂ᵢ∂ⱼ. Acting with the symmetrized second D on the conserved
current distribution, itself D|x|⁻²/4, fixes the contact prescription.
We identify the Fourier transform on all Schwartz test functions. -/
noncomputable section
namespace AdS4CFT3.CFT.Stress
open Spin Riesz Current Real Set Filter MeasureTheory FourierTransform TemperedDistribution Laplacian LineDeriv
open scoped SchwartzMap FourierTransform Topology

def D (i j : Fin 3) (t : 𝓢'(E3,ℂ)) : 𝓢'(E3,ℂ) :=
  (δ i j:ℂ) • (Δ t) - ∂_{axis i} (∂_{axis j} t)

def term (i j k l : Fin 3) : 𝓢'(E3,ℂ) := D i j (current k l)

def stress (i j k l : Fin 3) : 𝓢'(E3,ℂ) :=
  (1/24:ℂ) • (term i k j l + term i l j k - term i j k l)

def poly4 (i j k l : Fin 3) : E3→ℂ :=
  poly j l * poly i k + poly j k * poly i l - poly k l * poly i j

lemma poly4_growth (i j k l : Fin 3) : (poly4 i j k l).HasTemperateGrowth :=
  (((poly_growth j l).mul (poly_growth i k)).add ((poly_growth j k).mul (poly_growth i l))).sub
    ((poly_growth k l).mul (poly_growth i j))

lemma fourier_D (i j : Fin 3) (t : 𝓢'(E3,ℂ)) :
    𝓕 (D i j t) = (-(2*(π:ℂ))^2) • smulLeftCLM ℂ (poly i j) (𝓕 t) := by
  rw [D,fourier_sub,fourier_smul,fourier_lap,fourier_hessian,poly,
    smulLeftCLM_sub (scalarSq_growth i j) ((coord_growth j).mul (coord_growth i)),smulLeftCLM_smul sqNorm_growth]
  change _ = (-(2*(π:ℂ))^2) • ((δ i j:ℂ) • smulLeftCLM ℂ sqNorm (𝓕 t) - smulLeftCLM ℂ (coord j * coord i) (𝓕 t))
  module

lemma fourier_term (i j k l : Fin 3) :
    𝓕 (term i j k l) = (4*(π:ℂ)^5) • smulLeftCLM ℂ (poly k l * poly i j) dual := by
  rw [term,fourier_D,current_fourier_polynomial,map_smul,smulLeftCLM_smulLeftCLM_apply (poly_growth k l) (poly_growth i j)]
  module

theorem fourier_stress_polynomial (i j k l : Fin 3) :
    𝓕 (stress i j k l) = ((π:ℂ)^5/6) • smulLeftCLM ℂ (poly4 i j k l) dual := by
  rw [stress,fourier_smul,fourier_sub,FourierAdd.fourier_add,fourier_term,fourier_term,fourier_term,poly4,
    smulLeftCLM_sub (((poly_growth j l).mul (poly_growth i k)).add ((poly_growth j k).mul (poly_growth i l))) ((poly_growth k l).mul (poly_growth i j)),
    smulLeftCLM_add ((poly_growth j l).mul (poly_growth i k)) ((poly_growth j k).mul (poly_growth i l))]
  change _ = ((π:ℂ)^5/6) • (smulLeftCLM ℂ (poly j l*poly i k) dual + smulLeftCLM ℂ (poly j k*poly i l) dual - smulLeftCLM ℂ (poly k l*poly i j) dual)
  module

def p (ξ : E3) (i j : Fin 3) : ℝ := δ i j*‖ξ‖^2 - ξ i*ξ j

def symbol (ξ : E3) (i j k l : Fin 3) : ℝ :=
  π^5/(6*‖ξ‖)*(p ξ i k*p ξ j l+p ξ i l*p ξ j k-p ξ i j*p ξ k l)

lemma poly_real (ξ : E3) (i j : Fin 3) : poly i j ξ = (p ξ i j:ℂ) := by
  simp [poly,p,coord_apply,sqNorm]; ring

/-- Fourier transform as an ordinary locally integrable multiplier, including tests crossing zero. -/
theorem stress_fourier (i j k l : Fin 3) (f : 𝓢(E3,ℂ)) :
    𝓕 (stress i j k l) f = ∫ ξ : E3, symbol ξ i j k l • f ξ := by
  rw [fourier_stress_polynomial]
  change ((π:ℂ)^5/6)*dual (SchwartzMap.smulLeftCLM ℂ (poly4 i j k l) f) = _
  rw [distribution_apply,pair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
  change ((π:ℂ)^5/6) * (power (1/2) ξ • ((SchwartzMap.smulLeftCLM ℂ (poly4 i j k l) f) ξ)) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (poly4_growth i j k l)]
  simp only [power,show -(2*(1/2:ℝ))= -1 by norm_num,Real.rpow_neg_one,poly4,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,poly_real,
    smul_eq_mul,Complex.real_smul,symbol]
  push_cast
  field_simp [show (‖ξ‖:ℂ)≠0 by exact_mod_cast (norm_pos_iff.mpr hξ).ne']

end AdS4CFT3.CFT.Stress
