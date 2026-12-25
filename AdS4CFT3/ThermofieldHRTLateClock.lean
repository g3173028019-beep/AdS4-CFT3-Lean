import AdS4CFT3.ThermofieldHRTLogCollar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The connected TFD branch reaches arbitrarily late boundary time

The logarithmic lower barrier is integrated on a subinterval of the
actual physical sheet. The true boundary clock differs from its EF
delay by a finite tortoise term even when the radial turn approaches
the critical interior tube. The conclusion is for every nonextremal
RN charge and each fixed, positive UV cutoff; no monotonicity of the
time parametrization has been put in by hand.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT

theorem delay_log_lower {α ε r : ℝ} (A : 0≤α) (S : α<3) (E : ε∈Ioo (0:ℝ) 1)
    (R : r∈Ioo (1:ℝ) (maxDepth α)) (fit : coreScale α r≤bandEdge ε) :
    delayBound α*(log (bandEdge ε)-log (coreScale α r))≤delay α r (cutoffS ε r) := by
  have dp := delta_positive A S (zero_lt_one.trans R.1).le R.2
  have L : 0<coreScale α r := sqrt_pos.mpr dp
  obtain ⟨H,ext⟩ := cutoff_contains_collar E R.1
  obtain ⟨top,strict,_⟩ := actual_cut E R.1
  have regular := (regular_integrals A S R top.le strict).1
  have C : IntervalIntegrable (fun s=>delayBound α/s) volume (coreScale α r) (bandEdge ε) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le fit]
    exact continuousOn_const.div continuous_id.continuousOn (fun s U=>(L.trans_le U.1).ne')
  have D : IntervalIntegrable (timeElement α r) volume (coreScale α r) (bandEdge ε) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le fit]; intro s U
    exact (continuous_tip A S R (L.trans_le U.1).le (U.2.trans_lt (ext.trans_lt strict))).1.continuousWithinAt
  have M := intervalIntegral.integral_mono_on (μ:=volume) fit C D
    (fun s U=>collar_one_over_s A S R U.1 (U.2.trans_lt (ext.trans_lt strict)))
  have N : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (cutoffS ε r))] timeElement α r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s U
    obtain ⟨_,P,B⟩ := tip_quantities A S R U.1.le (U.2.trans_lt strict)
    exact (div_pos (mul_pos (by norm_num) (zero_lt_one.trans R.1)) (mul_pos P B)).le
  have K := M.trans (intervalIntegral.integral_mono_interval L.le fit ext N regular)
  have eq : (∫s in coreScale α r..bandEdge ε,delayBound α/s)=delayBound α*(log (bandEdge ε)-log (coreScale α r)) := by
    simp_rw [div_eq_mul_inv]; rw [intervalIntegral.integral_const_mul,integral_inv_of_pos L H,log_div H.ne' L.ne']
  rw [eq] at K; exact K

theorem collar_shrinks {α : ℝ} (A : 0≤α) (S : α<3) :
    Tendsto (coreScale α) (𝓝[<] (maxDepth α)) (𝓝[>] 0) := by
  have C : Continuous (coreScale α) := by unfold coreScale distanceToCritical; fun_prop
  have zero : coreScale α (maxDepth α)=0 := by simp [coreScale,distanceToCritical,(max_depth_properties A S).2]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · rw [←zero]; exact C.continuousAt.continuousWithinAt
  · filter_upwards [Ioo_mem_nhdsLT (max_depth_properties A S).1] with r R
    exact sqrt_pos.mpr (delta_positive A S (zero_lt_one.trans R.1).le R.2)

theorem late_EF_delay {α ε : ℝ} (A : 0≤α) (S : α<3) (E : ε∈Ioo (0:ℝ) 1) :
    Tendsto (fun r=>delay α r (cutoffS ε r)) (𝓝[<] (maxDepth α)) atTop := by
  have small := collar_shrinks A S
  have pos : 0<bandEdge ε := half_pos (sqrt_pos.mpr (sub_pos.mpr E.2))
  have M : Tendsto (fun r=> -(log (coreScale α r))) (𝓝[<] (maxDepth α)) atTop :=
    tendsto_neg_atTop_iff.mpr (tendsto_log_nhdsGT_zero.comp small)
  have Z := (tendsto_atTop_add_const_left _ (log (bandEdge ε)) M).const_mul_atTop (collar_bound_positive A S).2
  apply tendsto_atTop_mono' _ _ Z
  filter_upwards [Ioo_mem_nhdsLT (max_depth_properties A S).1,
    (tendsto_nhdsWithin_iff.mp small).1.eventually_lt_const pos] with r R bound
  simpa only [←sub_eq_add_neg] using delay_log_lower A S E R bound.le

theorem late_boundary_clock {α ε : ℝ} (A : 0≤α) (S : α<3) (E : ε∈Ioo (0:ℝ) 1) :
    Tendsto (cutoffTime α ε) (𝓝[<] (maxDepth α)) atTop := by
  have H := (late_EF_delay A S E).atTop_add (finite_matching_constant A S).neg
  have B := H.atTop_add (tendsto_const_nhds (x:=tortoise α ε))
  apply B.congr; intro r; unfold cutoffTime rightV; ring

#print axioms delay_log_lower
#print axioms late_boundary_clock
end AdS4CFT3.ThermofieldHRT
