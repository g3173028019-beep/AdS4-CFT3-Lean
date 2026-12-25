import AdS4CFT3.HydroElectricRNAllMomentumCrossing
import AdS4CFT3.HydroElectricRNLogarithmicMoment

/-!
# RN density sets the exact logarithmic absorptive-weight anomaly

The finite-bias second moment exists, but the third moment of each
nonzero diagonal source ceases to exist. A laboratory cutoff measures
the density difference via its logarithmic slope, an independent way
to obtain the radial ultraviolet coefficient without a pointwise fit.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand ElectricJet

theorem finite_bias_logarithmic_moment {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b)
    (kn : K≠0) (u v : Source) :
    Tendsto (fun x:ℝ=>Moment.thirdCut (difference β α b K u v) x/Real.log x) atTop
      (𝓝 (((stateDensity β b)^2-(stateDensity β α)^2)/4*physicalContinuum (1/β) K u v)) :=
  Moment.logarithmic_third (continuous_difference bp ap bt kn u v) (ultraviolet_bias_coefficient bp ap bt kn u v)

theorem diagonal_third_divergence {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b)
    (kn : K≠0) {u : Source} (un : u≠0) : ¬IntegrableOn (fun x:ℝ=>x^3*difference β α b K u u x) (Ioi (1:ℝ)) := by
  obtain ⟨p,h⟩:=positive_density_pair bp ap lt
  have q:0<(stateDensity β b)^2-(stateDensity β α)^2 := sub_pos.mpr (sq_lt_sq' (by linarith) h)
  apply Moment.third_not_integrable (continuous_difference bp ap (ap.trans lt) kn u u) _
    (ultraviolet_bias_coefficient bp ap (ap.trans lt) kn u u)
  exact mul_ne_zero (div_ne_zero q.ne' (by norm_num)) (physical_continuum_positive bp kn un).ne'

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
