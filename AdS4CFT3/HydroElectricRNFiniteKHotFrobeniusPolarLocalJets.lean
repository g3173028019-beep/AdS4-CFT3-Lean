import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarTipAnalytic
import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonFourthPhysical
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
/-!
# Actual local polar horizon derivative graph of arbitrary finite order
A genuine real-analytic extension at u=1 provides ordinary
iterated light derivatives at x=0. For the actual regular
polar master, the low-order field and slope coincide with
this analytic graph on a positive light radius interval,
including the horizon slope by continuity from the open
exterior. All subsequent analytic derivatives have
actual derivatives and continuous values there, with
no causal sign condition.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar

lemma analytic_iterated_deriv_on {g:ℝ→ℂ} (A:AnalyticAt ℝ g 0) {r:ℝ} (R:0<r):
    ∃ρ:ℝ,0<ρ∧ρ<r∧∀x∈Icc 0 ρ,∀n:ℕ,
      AnalyticAt ℝ (iteratedDeriv n g) x∧
      HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n+1) g x) x:=by
  obtain ⟨δ,D0,D⟩:=Metric.mem_nhds_iff.mp A.eventually_analyticAt
  let ρ:=min (δ/2) (r/2)
  have ρ0:0<ρ:=lt_min (by positivity) (by positivity)
  have ρr:ρ<r:=(min_le_right _ _).trans_lt (by linarith)
  have ρδ:ρ<δ:=(min_le_left _ _).trans_lt (by linarith)
  refine ⟨ρ,ρ0,ρr,?_⟩
  intro x X n
  have B:x∈ball (0:ℝ) δ:=by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg X.1]
    exact X.2.trans_lt ρδ
  have H:AnalyticAt ℝ g x:=D B
  have Hn:AnalyticAt ℝ (iteratedDeriv n g) x:=by rw [iteratedDeriv_eq_iterate];exact H.iterated_deriv n
  exact ⟨Hn,by rw [iteratedDeriv_succ];exact Hn.differentiableAt.hasDerivAt⟩

lemma actual_polar_local_analytic_jets {a K c r:ℝ} {s:ℂ}
    {Y D g:ℝ→ℂ} (R:Polar.Regular a K c s Y D)
    (A:AnalyticAt ℝ g 1) (r0:0<r) (r1:r<1)
    (H:EqOn Y g (Icc (1-r) 1)):
    let h:=fun x:ℝ=>g (1-x)
    ∃ρ:ℝ,0<ρ∧ρ<r∧
      EqOn (lightFieldOf Y) h (Icc 0 ρ)∧
      EqOn (lightSlopeOf D) (iteratedDeriv 1 h) (Ico 0 ρ)∧
      ∀x∈Icc 0 ρ,∀n:ℕ,AnalyticAt ℝ (iteratedDeriv n h) x∧
        HasDerivAt (iteratedDeriv n h) (iteratedDeriv (n+1) h x) x:=by
  let h:=fun x:ℝ=>g (1-x)
  have A0:AnalyticAt ℝ h 0:=by
    have C:AnalyticAt ℝ (fun x:ℝ=>1-x) 0:=analyticAt_const.sub analyticAt_id
    have A':AnalyticAt ℝ g ((fun x:ℝ=>1-x) 0):=by simpa using A
    exact A'.comp (f:=fun x:ℝ=>1-x) C
  obtain ⟨ρ,ρ0,ρr,J⟩:=analytic_iterated_deriv_on A0 r0
  have ρ1:ρ<1:=ρr.trans r1
  have E:EqOn (lightFieldOf Y) h (Icc 0 ρ):=by
    intro x X
    apply H
    exact ⟨by linarith [X.2],by linarith [X.1]⟩
  have S:EqOn (lightSlopeOf D) (iteratedDeriv 1 h) (Ioo 0 ρ):=by
    intro x X
    have P:=lightFieldD R (show x∈Ioo 0 1 from ⟨X.1,X.2.trans ρ1⟩)
    have Q:HasDerivAt h (iteratedDeriv 1 h x) x:=by
      simpa only [iteratedDeriv_zero] using (J x (Ioo_subset_Icc_self X) 0).2
    have W:lightFieldOf Y=ᶠ[𝓝 x] h:=by
      filter_upwards [Ioo_mem_nhds X.1 X.2] with y Y
      exact E (Ioo_subset_Icc_self Y)
    exact (P.congr_of_eventuallyEq W.symm).unique Q
  have Q0:lightSlopeOf D 0=iteratedDeriv 1 h 0:=by
    have T':Tendsto (lightSlopeOf D) (𝓝[>](0:ℝ)) (𝓝 (lightSlopeOf D 0)):=
      end_left (lightSlopeC R)
    have U:ContinuousAt (iteratedDeriv 1 h) 0:=(J 0 ⟨le_rfl,ρ0.le⟩ 1).1.continuousAt
    have V:Tendsto (lightSlopeOf D) (𝓝[>](0:ℝ)) (𝓝 (iteratedDeriv 1 h 0)):=by
      apply (U.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ρ0)] with x X H
      exact (S ⟨X,H⟩).symm
    exact tendsto_nhds_unique T' V
  refine ⟨ρ,ρ0,ρr,E,?_,J⟩
  intro x X
  rcases X.1.eq_or_lt with T|T
  · subst x;exact Q0
  · exact S ⟨T,X.2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
