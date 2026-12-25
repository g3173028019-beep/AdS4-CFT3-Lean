import AdS4CFT3.ThermalHairShearUVHeight
import AdS4CFT3.ThermalHairJostIntegrableEnds

/-!
# The nonuniform shear source and renormalized momentum at infinity

Y=Ψ/f and J=f E−Ψ, with f the zero-energy unit-flux height, obey an
integrable transfer system. Both coefficients are O(r⁻²), even though
the original dual metric master generically has linear growth.
Their finite normalized limits retain the momentum and frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter MeasureTheory
open scoped Topology

structure AdSEnd (R : ℝ) (D S : ℝ→ℝ) : Prop where
  radius : 0<R
  speed : ContinuousOn S (Ioi R)
  positive : ∀ x,R<x → 0<S x
  lapse : ContinuousOn D (Ioi R)
  unit : Tendsto (shearP S) atTop (𝓝 1)
  lapseUnit : Tendsto D atTop (𝓝 1)

variable {R q : ℝ} {D S : ℝ→ℝ} {ψ : ℝ→ℂ} {z : ℂ}

def Y (R : ℝ) (S : ℝ→ℝ) (ψ : ℝ→ℂ) (r : ℝ) := ψ r/(height R S r:ℂ)
def J (R : ℝ) (S : ℝ→ℝ) (ψ : ℝ→ℂ) (r : ℝ) := (height R S r:ℂ)*flux S ψ r-ψ r
def alphaUV (R : ℝ) (S : ℝ→ℝ) (r : ℝ) := ((shearP S r:ℂ)*(height R S r:ℂ)^2)⁻¹
def betaUV (R q : ℝ) (z : ℂ) (D S : ℝ→ℝ) (r : ℝ) := waveLoad D S q z r*(height R S r:ℂ)^2

lemma Master.Y_jet (H : Master R q z D S ψ) (G : AdSEnd R D S)
    {r : ℝ} (rx : R<r) (n : height R S r≠0) :
    HasDerivAt (Y R S ψ) (alphaUV R S r*J R S ψ r) r := by
  have d:=(height_jet G.radius G.speed G.positive rx).ofReal_comp
  apply ((H.field r rx).hasDerivAt.fun_div d (Complex.ofReal_ne_zero.mpr n)).congr_deriv
  unfold alphaUV J flux Jost.momentum
  rw [Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr n,Complex.ofReal_ne_zero.mpr (shearP_pos G.radius G.positive rx).ne'] <;> ring

lemma Master.J_jet (H : Master R q z D S ψ) (G : AdSEnd R D S)
    {r : ℝ} (rx : R<r) (n : height R S r≠0) :
    HasDerivAt (J R S ψ) (betaUV R q z D S r*Y R S ψ r) r := by
  have d:=(height_jet G.radius G.speed G.positive rx).ofReal_comp
  apply ((d.fun_mul (H.wave r rx)).fun_sub (H.field r rx).hasDerivAt).congr_deriv
  unfold betaUV Y flux Jost.momentum; rw [Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr n,Complex.ofReal_ne_zero.mpr (shearP_pos G.radius G.positive rx).ne'] <;> ring

lemma rescaled_load (D S : ℝ→ℝ) (q : ℝ) (z : ℂ) {r : ℝ} (p : r≠0) (s : S r≠0) :
    waveLoad D S q z r*(r:ℂ)^4=(q:ℂ)^2*(D r:ℂ)+z^2/(shearP S r:ℂ) := by
  unfold waveLoad timeWeight shearP; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr p,Complex.ofReal_ne_zero.mpr s] <;> ring

theorem AdSEnd.transfer_asymptotics (G : AdSEnd R D S) (q : ℝ) (z : ℂ) :
    Tendsto (fun r:ℝ=>alphaUV R S r*(r:ℂ)^2) atTop (𝓝 1) ∧
    Tendsto (fun r:ℝ=>betaUV R q z D S r*(r:ℂ)^2) atTop (𝓝 ((q:ℂ)^2+z^2)) := by
  obtain ⟨H,hTop⟩:=height_boundary G.radius G.speed G.positive G.unit
  have h:Tendsto (fun r:ℝ=>(height R S r:ℂ)/(r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp H
  have speed:Tendsto (fun r=>(shearP S r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp G.unit
  have lapse:Tendsto (fun r=>(D r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp G.lapseUnit
  constructor
  · have t:=(speed.mul (h.pow 2)).inv₀ (by norm_num)
    simp only [one_pow,mul_one,inv_one] at t; apply t.congr'
    filter_upwards [eventually_gt_atTop R,hTop.eventually (eventually_gt_atTop 0)] with r e hn
    unfold alphaUV; field_simp [Complex.ofReal_ne_zero.mpr (G.radius.trans e).ne',
      Complex.ofReal_ne_zero.mpr (show 0<height R S r from hn).ne',Complex.ofReal_ne_zero.mpr (shearP_pos G.radius G.positive e).ne'] <;> ring
  · have t:=((lapse.const_mul ((q:ℂ)^2)).add ((tendsto_const_nhds (x:=(z^2))).div speed one_ne_zero)).mul (h.pow 2)
    simp only [one_pow,mul_one,div_one] at t
    apply (show Tendsto _ atTop (𝓝 ((q:ℂ)^2+z^2)) from t).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    simp only [Pi.div_apply] 
    rw [←rescaled_load D S q z (G.radius.trans e).ne' (G.positive r e).ne']
    unfold betaUV; field_simp [Complex.ofReal_ne_zero.mpr (G.radius.trans e).ne'] <;> ring

#print axioms AdSEnd.transfer_asymptotics
end AdS4CFT3.Scalar.Thermal.Shear
