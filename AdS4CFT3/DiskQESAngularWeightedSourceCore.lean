import AdS4CFT3.DiskQESAngularSources

/-!
# Actual local Green inversion for noncompact weighted angular sources

The compact-interior source condition is too strong for the
cubic n/3n forcing of a generic smooth QES wave: even outside
the support of the leading entropy gradient, the homogeneous
normal response is not identically zero. Here the two physical
Green integrals need only exist on their actual split intervals.
Interior continuity and these weighted integral conditions
suffice for the genuine local sourced Jacobi equation. Endpoint
regularity is an independent weighted asymptotic problem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

structure SplitWeightedSource (n : ℝ) (j : ℝ→ℝ) : Prop where
  interiorContinuous : ContinuousOn j (Ioo 0 1)
  rimIntegral : ∀t∈Ioo (0:ℝ) 1,IntervalIntegrable (fun s=>anchorMode n s*j s) volume 0 t
  axisIntegral : ∀t∈Ioo (0:ℝ) 1,IntervalIntegrable (fun s=>U n s*j s) volume t 1

theorem compact_source_is_split_weighted (n : ℝ) {j : ℝ→ℝ} (J : InteriorSource j):
    SplitWeightedSource n j := by
  obtain ⟨A,B⟩:=integrands_cont n J
  exact ⟨J.continuous.continuousOn,fun t _=>A.intervalIntegrable _ _,fun t _=>B.intervalIntegrable _ _⟩

theorem split_weighted_coef_d {n : ℝ} {j : ℝ→ℝ} (S : SplitWeightedSource n j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (fromRim n j) (anchorMode n t*j t) t ∧
      HasDerivAt (toAxis n j) (-(U n t*j t)) t := by
  have A (x:ℝ) (X:x∈Ioo (0:ℝ) 1):ContinuousAt (fun x=>anchorMode n x*j x) x :=
    (anchor_deriv n X.1.le X.2).continuousAt.mul (S.interiorContinuous.continuousAt (Ioo_mem_nhds X.1 X.2))
  have B (x:ℝ) (X:x∈Ioo (0:ℝ) 1):ContinuousAt (fun x=>U n x*j x) x :=
    (UD n X.1.le X.2).continuousAt.mul (S.interiorContinuous.continuousAt (Ioo_mem_nhds X.1 X.2))
  exact ⟨intervalIntegral.integral_hasDerivAt_right (S.rimIntegral t T)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo A t T) (A t T),
    intervalIntegral.integral_hasDerivAt_left (S.axisIntegral t T)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo B t T) (B t T)⟩

theorem weighted_response_deriv {n : ℝ} {j : ℝ→ℝ} (S : SplitWeightedSource n j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (response n j) (responseSlope n j t) t := by
  obtain ⟨A,B⟩:=split_weighted_coef_d S T
  apply (((UD n T.1.le T.2).neg.fun_mul A).fun_sub ((anchor_deriv n T.1.le T.2).fun_mul B)).congr_deriv
  unfold responseSlope;simp only [Pi.neg_apply];ring

theorem weighted_response_current {n : ℝ} {j : ℝ→ℝ} (S : SplitWeightedSource n j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    p t*deriv (response n j) t=responseFlux n j t := by
  rw [(weighted_response_deriv S T).deriv]
  have A:=current n T.1 T.2;rw [(UD n T.1.le T.2).deriv] at A
  unfold responseSlope responseFlux;rw [←A,←anchor_current n T];ring

theorem weighted_response_flux_d {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : SplitWeightedSource n j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (responseFlux n j) (n^2*w t*response n j t+j t) t := by
  obtain ⟨A,B⟩:=split_weighted_coef_d S T
  apply (((JD n T.1 T.2).neg.fun_mul A).fun_sub ((anchor_equation n T).fun_mul B)).congr_deriv
  unfold response;simp only [Pi.neg_apply];linear_combination (j t)*flux_normalized N T

theorem actual_weighted_response_equation {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : SplitWeightedSource n j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>p x*deriv (response n j) x)
      (n^2*w t*response n j t+j t) t := by
  apply (weighted_response_flux_d N S T).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using weighted_response_current S X

#print axioms actual_weighted_response_equation
end AdS4CFT3.DiskQES.Angular
