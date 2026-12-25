import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Recovering actual Cartesian length from a viscosity-weighted radial front

The transformed velocity equation by itself says nothing about whether
the physical distance reaches both reservoirs. A strictly positive
uniform length density gives a proper global chart with a differentiable
inverse, so the stationary solution is defined for every physical x.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady

def lengthOf (w : ℝ→ℝ) (ξ : ℝ) := ∫z in (0:ℝ)..ξ,w z

theorem length_derivative {w : ℝ→ℝ} (c : Continuous w) (x : ℝ) :
    HasDerivAt (lengthOf w) (w x) x := intervalIntegral.integral_hasDerivAt_right
      (c.intervalIntegrable _ _) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem length_chord_floor {w : ℝ→ℝ} (c : Continuous w) {a : ℝ} (h : ∀z,a≤w z)
    {x y : ℝ} (xy : x≤y) : a*(y-x)≤lengthOf w y-lengthOf w x := by
  have m:=intervalIntegral.integral_mono_on (μ:=volume) xy (continuous_const.intervalIntegrable ..)
    (c.intervalIntegrable ..) (fun z _=>h z)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at m
  have t:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (c.intervalIntegrable 0 x) (c.intervalIntegrable x y)
  unfold lengthOf; linarith

theorem length_ends {w : ℝ→ℝ} (c : Continuous w) {a : ℝ} (ap : 0<a) (h : ∀z,a≤w z) :
    Tendsto (lengthOf w) atBot atBot ∧ Tendsto (lengthOf w) atTop atTop := by
  have zero:lengthOf w 0=0 := by simp [lengthOf]
  constructor
  · apply tendsto_atBot_mono' _ _ (tendsto_id.const_mul_atBot ap)
    filter_upwards [eventually_le_atBot (0:ℝ)] with x xp
    have b:=length_chord_floor c h xp; rw [zero] at b; change lengthOf w x≤a*x; linarith
  · apply tendsto_atTop_mono' _ _ (tendsto_id.const_mul_atTop ap)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x xp
    have b:=length_chord_floor c h xp; rw [zero] at b; change a*x≤lengthOf w x; linarith

/-- Positive bounded-below sampling density is sufficient; no bound
on its derivative and no analyticity of viscosity is imposed. -/
theorem full_length_chart {w : ℝ→ℝ} (c : Continuous w) {a : ℝ} (ap : 0<a) (h : ∀z,a≤w z) :
    ∃ Φ : ℝ ≃o ℝ, (∀z:ℝ,Φ z=lengthOf w z) ∧ (∀z:ℝ,HasDerivAt Φ (w z) z) ∧
      (∀x:ℝ,HasDerivAt Φ.symm (w (Φ.symm x))⁻¹ x) := by
  have s:StrictMono (lengthOf w) := strictMono_of_deriv_pos (fun z=>by rw [(length_derivative c z).deriv]; exact ap.trans_le (h z))
  have lc:Continuous (lengthOf w) := continuous_iff_continuousAt.mpr (fun z=>(length_derivative c z).continuousAt)
  obtain ⟨L,R⟩:=length_ends c ap h
  let Φ:=StrictMono.orderIsoOfSurjective (lengthOf w) s (lc.surjective R L)
  have d:∀z:ℝ,HasDerivAt Φ (w z) z := fun z=>length_derivative c z
  refine ⟨Φ,fun _=>rfl,d,?_⟩; intro x
  apply HasDerivAt.of_local_left_inverse Φ.symm.continuous.continuousAt (d (Φ.symm x)) (ap.trans_le (h _)).ne'
  exact Eventually.of_forall Φ.apply_symm_apply

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady
