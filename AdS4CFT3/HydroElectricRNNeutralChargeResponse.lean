import AdS4CFT3.HydroElectricRNNeutralViscousFront
import AdS4CFT3.HydroDensityHeatCapacities
import AdS4CFT3.PlanarKubo

/-!
# Charge susceptibility and diffusion along the neutral stress front

At fixed *local* pressure use Q, not an independent temperature
perturbation, to vary the bulk state. The radius and shear viscosity are
even in Q. The charge susceptibility n_α at zero bias is rT, while the
neutral incoherent conductivity is 1 in the stated bulk Maxwell units.
This determines the coefficients of the odd-in-charge front equation.
-/
noncomputable section
set_option maxHeartbeats 390000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

def neutralRadius (p : ℝ) := p^(1/3:ℝ)
def neutralTemperature (p : ℝ) := RN.horizonTemp 0 (neutralRadius p)
def susceptibility (p : ℝ) := neutralRadius p*neutralTemperature p
def neutralκ (p v : ℝ) := neutralTemperature p/(1-v^2)
def convected (p v : ℝ) := susceptibility p*drift v
def physicalRate (p v : ℝ) := convected p v/neutralκ p v
def reservoir (j p v : ℝ) := j/convected p v

theorem susceptibility_positive {p : ℝ} (pp : 0<p) : 0<susceptibility p := by
  have r:0<neutralRadius p := Real.rpow_pos_of_pos pp _
  have t:0<neutralTemperature p := by unfold neutralTemperature RN.horizonTemp;norm_num;positivity
  exact mul_pos r t

theorem subluminal_transport {p v : ℝ} (pp : 0<p) (vp : 0<v) (vl : v<1) :
    0<neutralκ p v ∧ 0<convected p v ∧ 0<physicalRate p v := by
  have r:0<neutralRadius p := Real.rpow_pos_of_pos pp _
  have t:0<neutralTemperature p := by unfold neutralTemperature RN.horizonTemp;norm_num;positivity
  have d:0<1-v^2 := by nlinarith only [mul_pos (sub_pos.mpr vl) (show 0<1+v by positivity)]
  have k:=div_pos t d;have c:=mul_pos (susceptibility_positive pp) (div_pos vp (Real.sqrt_pos_of_pos d))
  exact ⟨k,c,div_pos c k⟩

def forceOfQ (Q : ℝ) := 8*Real.pi*Q/(3-Q^2)

theorem force_slope_zero : HasDerivAt forceOfQ (8*Real.pi/3) 0 := by
  have h:=((hasDerivAt_id' (0:ℝ)).const_mul (8*Real.pi)).fun_div (((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_sub 3) (by norm_num)
  apply h.congr_deriv;norm_num;ring

/-- A general differentiable radius curve gives the same linear
charge derivative at neutrality; the derivative of the background
radius multiplies the vanishing background charge. -/
theorem density_slope_zero {r : ℝ→ℝ} {dr : ℝ} (d : HasDerivAt r dr 0) :
    HasDerivAt (fun q=>RN.numberDensity q (r q)) (2*(r 0)^2) 0 := by
  apply (((hasDerivAt_id' (0:ℝ)).const_mul 2).fun_mul (d.fun_pow 2)).congr_deriv
  norm_num

theorem neutral_response_ratio (p : ℝ) :
    (2*(neutralRadius p)^2)/(8*Real.pi/3)=susceptibility p := by
  unfold susceptibility neutralTemperature RN.horizonTemp;field_simp [Real.pi_ne_zero];ring

/-- The conductivity used here is the neutral regular Kubo readback,
not the divergent total DC conductivity at nonzero background charge. -/
theorem neutral_kubo_units :
    Tendsto (fun ω:ℝ=>DC.optical (a:=0) (by norm_num) (by norm_num) 1 ω) (𝓝[≠] 0) (𝓝 (1:ℂ)) := by
  have h:=DC.pole_subtracted (a:=0) (μ:=0) (g:=1) (by norm_num) (by norm_num) (by norm_num)
  norm_num [DC.entropy,DC.temp,DC.enthalpy,DC.energy,DC.pressure,Real.pi_ne_zero] at h
  convert h using 2 <;> field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
