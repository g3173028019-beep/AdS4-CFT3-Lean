import AdS4CFT3.DiskQESAngularRegularOptimumActualCubicGraph
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # True angular normalizable rim order from curl compatibility and strong Euler

The regular radial inverse R and its radial derivative vanish at
the conformal rim. Their angular derivatives there vanish too.
Symmetry of the actual second Fréchet derivative then proves that
the angular derivative of R has a quadratic radial zero. True
curl compatibility and the angular rim trace give
A(t,φ)=∫₀ᵗ ∂φR(s,φ)ds, hence a uniform cubic angular inverse
trace. Both true nonlinear momenta now have their correct
physical UV orders: finite radial flux and angular flux O(t).
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval ContDiff
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_regular_chart_mixed_partials_commute {R : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 R) (x : ℝ×ℝ):
    compactChartPartialR (compactChartPartialA R) x=
      compactChartPartialA (compactChartPartialR R) x := by
  have D:ContDiff ℝ 1 (fderiv ℝ R):=C.fderiv_right (m:=1) (by decide)
  have H:=C.contDiffAt.isSymmSndFDerivAt (x:=x) (by simp : minSmoothness ℝ 2≤(2:ℕ∞ω))
  unfold compactChartPartialR compactChartPartialA
  rw [fderiv_clm_apply (D.differentiable (by norm_num) x) (differentiableAt_const _),
    fderiv_clm_apply (D.differentiable (by norm_num) x) (differentiableAt_const _)]
  simp [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  exact H _ _

theorem regular_zero_first_jet_field_quadratic_bound {R : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 2 R) (P : CirclePeriodicGraph (compactChartGraph R))
    (Z0 : ∀φ,R (0,φ)=0) (Z1 : ∀φ,compactChartPartialR R (0,φ)=0):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ,|R (t,φ)|≤m*t^2 := by
  have P0:ContDiff ℝ 1 (compactChartPartialR R):=(smooth_compact_chart_partials_contDiff C).1
  have Q:CirclePeriodicGraph (compactChartGraph (compactChartPartialR R)):=
    fun t φ=>regular_radial_partial_periodic (C.of_le (by decide)) P t φ
  obtain ⟨m,M,H⟩:=actual_regular_primitive_quadratic_rim_bound P0 Q Z1
  refine ⟨m,M,?_⟩
  intro t T φ
  have C0:Continuous (fun s:ℝ=>compactChartPartialR R (s,φ)):=P0.continuous.comp (continuous_id.prodMk continuous_const)
  have E:(∫s in 0..t,compactChartPartialR R (s,φ))=R (t,φ)-R (0,φ):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>actual_chart_radial_hasDerivAt (C.of_le (by decide)) s φ)
      (C0.intervalIntegrable _ _)
  rw [Z0,sub_zero] at E
  have B:=H t T φ
  rw [show anchoredRegularPhysicalPrimitive (compactChartPartialR R) t φ=R (t,φ) from E] at B
  exact B

theorem actual_regular_inverse_angular_radial_primitive {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    A (t,φ)=anchoredRegularPhysicalPrimitive (compactChartPartialA R) t φ := by
  have D:Continuous (fun s:ℝ=>compactChartPartialR A (s,φ)):=
    (actual_chart_partial_continuous_of_c1 S.angularSmooth).1.comp (continuous_id.prodMk continuous_const)
  unfold anchoredRegularPhysicalPrimitive
  rw [intervalIntegral.integral_congr (g:=fun s=>compactChartPartialR A (s,φ)) (fun s X=>by
    rw [uIcc_of_le T.1] at X
    exact (sub_eq_zero.mp (S.curl s ⟨X.1,X.2.trans T.2⟩ φ)).symm),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>actual_chart_radial_hasDerivAt S.angularSmooth s φ)
      (D.intervalIntegrable _ _),actual_regular_inverse_angular_rim_zero S.angularSmooth.continuous S.angularPeriodic S.angularRep φ,sub_zero]

theorem actual_regular_inverse_angular_cubic_bound {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 3 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ,|A (t,φ)|≤m*t^3 := by
  have P:ContDiff ℝ 2 (compactChartPartialA R):=
    (CR.fderiv_right (m:=2) (by decide)).clm_apply contDiff_const
  have Q:CirclePeriodicGraph (compactChartGraph (compactChartPartialA R)):=by
    intro t φ
    change compactChartPartialA R (t,φ+2*π)=compactChartPartialA R (t,φ)
    rw [←compact_chart_angular_eq (CR.of_le (by decide)),←compact_chart_angular_eq (CR.of_le (by decide)),
      smooth_compact_graph_angular_periodic (CR.of_le (by decide)) S.radialPeriodic]
  have V0:∀φ,compactChartPartialA R (0,φ)=0:=by
    intro φ
    have W:=actual_regular_inverse_radial_rim_zero CR.continuous S.radialPeriodic S.radialRep
    rw [←actual_chart_angular_partial_of_c1 S.radialSmooth]
    rw [show (fun η=>R (0,η))=fun _=>0 from funext W,deriv_const]
  have V1:∀φ,compactChartPartialR (compactChartPartialA R) (0,φ)=0:=by
    intro φ
    rw [actual_regular_chart_mixed_partials_commute (CR.of_le (by decide)),
      ←actual_chart_angular_partial_of_c1 (show ContDiff ℝ 1 (compactChartPartialR R) from
        (smooth_compact_chart_partials_contDiff (CR.of_le (by decide))).1)]
    rw [show (fun η=>compactChartPartialR R (0,η))=fun _=>0 from funext Z,deriv_const]
  obtain ⟨m,M,H⟩:=regular_zero_first_jet_field_quadratic_bound P Q V0 V1
  refine ⟨m,M,?_⟩
  intro t T φ
  rw [actual_regular_inverse_angular_radial_primitive S T φ]
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=m*t^2)
    (f:=fun s:ℝ=>compactChartPartialA R (s,φ)) (fun s X=>by
      rw [uIoc_of_le T.1] at X
      rw [Real.norm_eq_abs]
      exact (H s ⟨X.1.le,X.2.trans T.2⟩ φ).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ X.1.le X.2 2) M))
  unfold anchoredRegularPhysicalPrimitive
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg T.1] at I
  exact I.trans_eq (by ring)

#print axioms actual_regular_inverse_angular_cubic_bound
end AdS4CFT3.DiskQES.Angular
