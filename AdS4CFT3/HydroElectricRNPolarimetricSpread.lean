import AdS4CFT3.HydroElectricRNHighPolarization
import AdS4CFT3.HydroNonlinearRNPolarimetricTwist

/-!
# Non-saturation of the integrated polarimetric spread

The integrated and high-frequency traceless matrices point in different
directions: the former carries a nonzero off-diagonal charge shift,
whereas the latter is diagonal. It follows that a frequency-independent
polarizer cannot achieve the full integrated spread. The exceptional
value K²=1 depends on the stated source normalization; there the leading
ultraviolet matrix is isotropic and this test is inconclusive.
-/
noncomputable section
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

def twistReading (β α b K ω : ℝ) :=
  3*pressureShift β α b*(2*difference β α b K metric electricSource ω)-
    2*densityShift β α b*(difference β α b K metric metric ω-difference β α b K electricSource electricSource ω)

/-- The twist has a density-dependent amplitude. Its sign at high
frequency changes on the two sides of unit normalized momentum. -/
theorem optical_twist_limit {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b) (kn : K≠0) :
    Tendsto (fun ω:ℝ=>ω^4*twistReading β α b K ω) atTop
      (𝓝 (-2*densityShift β α b * densityTail β α b*K^2*(K^2-1))) := by
  obtain ⟨A,B,C⟩:=uv_entries bp ap bt kn
  have E:=((B.const_mul 2).const_mul (3*pressureShift β α b)).sub ((A.sub C).const_mul (2*densityShift β α b))
  convert E using 2 <;> simp only [twistReading] <;> ring

/-- Strict as an ordinary integral of experimental contrasts; no
uniform convergence over all frequencies is needed. -/
theorem strict_total_redistribution {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) (anis : K^2≠1) :
    momentScale β K*bandRadius (3*pressureShift β α b) (2*densityShift β α b)<∫ω:ℝ,opticalSpread β α b K ω := by
  have nonzero: -2*densityShift β α b * densityTail β α b*K^2*(K^2-1)≠0 := by
    apply mul_ne_zero _ (sub_ne_zero.mpr anis)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (density_shift_positive bp lt).ne')
      (positive_tail_scale bp ap lt).ne') (pow_ne_zero 2 kn)
  obtain ⟨ω,w⟩:=((optical_twist_limit bp ap (ap.trans lt) kn).eventually_ne nonzero).exists
  exact one_frequency_strict (ω:=ω) bp ap lt kn (right_ne_zero_of_mul w)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
