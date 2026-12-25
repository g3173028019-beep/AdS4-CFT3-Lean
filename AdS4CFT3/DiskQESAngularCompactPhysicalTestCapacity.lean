import AdS4CFT3.DiskQESAngularExactAreaForceCapacity
import AdS4CFT3.DiskQESAngularSmoothCompactLinearFields

/-!
# Finite capacity of actual smooth compact interior physical test surfaces
The exact weak QES area-work capacity is finite on
every actual compactly supported smooth periodic chart
test: both weighted derivatives are true disk L² and
vanish off the radial support strip bounded away
from the conformal rim. Thus the apparent factor 1/t
in the nonlinear current's saturated work is harmless.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_weak_test_capacity_density_measurable (v : DiskEnergyHilbert):
    AEStronglyMeasurable (actualWeakTestCapacityDensity v) diskMeasure := by
  have R: AEMeasurable (fun x=>v 0 x) diskMeasure:=(Lp.memLp (v 0)).aestronglyMeasurable.aemeasurable
  have A: AEMeasurable (fun x=>v 1 x) diskMeasure:=(Lp.memLp (v 1)).aestronglyMeasurable.aemeasurable
  exact ((continuous_sqrt.measurable.comp_aemeasurable ((R.pow_const (2:ℕ)).add (A.pow_const (2:ℕ)))).div
    measurable_fst.aemeasurable).aestronglyMeasurable

theorem two_component_sqrt_bound (r a : ℝ):sqrt (r^2+a^2)≤|r|+|a| := by
  apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity)]
  nlinarith only [sq_abs r,sq_abs a,mul_nonneg (abs_nonneg r) (abs_nonneg a)]

theorem actual_compact_physical_test_capacity_integrable {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) {a b : ℝ} (A : 0<a) (B : b<1)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    Integrable (actualWeakTestCapacityDensity (diskEnergyVector (compact_chart_trial_physical C P A B S))) diskMeasure := by
  let G:=compact_chart_trial_physical C P A B S
  let v:=diskEnergyVector G
  have R:Integrable (fun x=>|v 0 x|) diskMeasure:=((Lp.memLp (v 0)).integrable (by norm_num)).abs
  have T:Integrable (fun x=>|v 1 x|) diskMeasure:=((Lp.memLp (v 1)).integrable (by norm_num)).abs
  have J:Integrable (fun x=>(|v 0 x|+|v 1 x|)/a) diskMeasure:=(R.add T).div_const a
  apply J.mono' (actual_weak_test_capacity_density_measurable v)
  have R0:((v 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR (compactChartGraph ψ):=(physical_weighted_R_memLp G).coeFn_toLp
  have T0:((v 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA (compactChartGraph ψ):=(physical_weighted_A_memLp G).coeFn_toLp
  filter_upwards [R0,T0,ae_actual_depth] with x RR TT X
  unfold actualWeakTestCapacityDensity
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sqrt_nonneg _) X.1.le)]
  by_cases Y:x.1∈Icc a b
  · exact (div_le_div_of_nonneg_right (two_component_sqrt_bound _ _) X.1.le).trans
      (div_le_div_of_nonneg_left (by positivity) A Y.1)
  · obtain ⟨U,V⟩:=compact_chart_derivatives_outside S (φ:=x.2) Y
    have VR:v 0 x=0:=by
      rw [RR]
      unfold physicalWeightedR measuredGraphR
      rw [U,mul_zero]
    have VA:v 1 x=0:=by
      rw [TT]
      unfold physicalWeightedA measuredGraphA
      rw [V,mul_zero]
    rw [VR,VA]
    simp

#print axioms actual_compact_physical_test_capacity_integrable
end AdS4CFT3.DiskQES.Angular
