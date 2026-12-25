import AdS4CFT3.DiskQESAngularRegularInverseRimTrace

/-!
# Uniform quadratic rim bound of the regular anchored physical primitive

The actual weighted energy forces both regular
unweighted inverse rim traces to vanish. A C¹ radial
representative then has derivative bounded on the
compact physical depth/angle chart, with actual
periodicity extending the bound to every angle. The
mean value theorem gives |R(t,φ)|≤C t and its
anchored height integral obeys |h(t,φ)|≤C t².
This is weaker than the cubic normalizable trace
of an individual physical finite trial, but suffices
for strong weighted-energy approximation by rim
cutoffs, eliminating an extra cubic premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem regular_radial_partial_periodic {R : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 R)
    (P : CirclePeriodicGraph (compactChartGraph R)) (t φ : ℝ):
    compactChartPartialR R (t,φ+2*π)=compactChartPartialR R (t,φ) := by
  rw [←actual_chart_radial_partial_of_c1 C,←actual_chart_radial_partial_of_c1 C]
  have E:(fun s=>R (s,φ+2*π))=(fun s=>R (s,φ)):=funext fun s=>P s φ
  rw [E]

theorem actual_regular_radial_partial_globally_bounded {R : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 R)
    (P : CirclePeriodicGraph (compactChartGraph R)):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ:ℝ,|compactChartPartialR R (t,φ)|≤m := by
  have C0:Continuous (compactChartPartialR R):=(actual_chart_partial_continuous_of_c1 C).1
  obtain ⟨m,H⟩:=(isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn C0.continuousOn
  refine ⟨max 0 m,le_max_left _ _,?_⟩
  intro t T φ
  obtain ⟨n,N,_⟩:=existsUnique_add_zsmul_mem_Ioc two_pi_pos φ (0:ℝ)
  have N0:φ+n • (2*π)∈Icc (0:ℝ) (2*π):=Ioc_subset_Icc_self (by simpa only [zero_add] using N)
  have Q:Function.Periodic (fun θ:ℝ=>compactChartPartialR R (t,θ)) (2*π):=
    fun θ=>regular_radial_partial_periodic C P t θ
  have W:=H (t,φ+n • (2*π)) ⟨T,N0⟩
  have E:compactChartPartialR R (t,φ+n • (2*π))=compactChartPartialR R (t,φ):=(Q.zsmul n) φ
  rw [Real.norm_eq_abs,E] at W
  exact W.trans (le_max_right _ _)

theorem actual_regular_primitive_quadratic_rim_bound {R : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 R)
    (P : CirclePeriodicGraph (compactChartGraph R)) (Z : ∀φ,R (0,φ)=0):
    ∃m≥0,∀t∈Icc (0:ℝ) 1,∀φ:ℝ,|anchoredRegularPhysicalPrimitive R t φ|≤m*t^2 := by
  obtain ⟨m,M,K⟩:=actual_regular_radial_partial_globally_bounded C P
  have L:∀t∈Icc (0:ℝ) 1,∀φ:ℝ,|R (t,φ)|≤m*t:=by
    intro t T φ
    by_cases X:t=0
    · rw [X,Z,abs_zero,mul_zero]
    have A:0<t:=lt_of_le_of_ne T.1 (Ne.symm X)
    have H:ContinuousOn (fun s:ℝ=>R (s,φ)) (Icc 0 t):=(C.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have D:DifferentiableOn ℝ (fun s:ℝ=>R (s,φ)) (Ioo 0 t):=
      fun s _=>(actual_chart_radial_hasDerivAt C s φ).differentiableAt.differentiableWithinAt
    obtain ⟨v,V,W⟩:=exists_deriv_eq_slope (fun s:ℝ=>R (s,φ)) A H D
    rw [actual_chart_radial_partial_of_c1 C (v,φ),Z,sub_zero,sub_zero] at W
    have Q:=K v ⟨V.1.le,V.2.le.trans T.2⟩ φ
    rw [W,abs_div,abs_of_pos A] at Q
    exact (div_le_iff₀ A).mp Q
  refine ⟨m,M,?_⟩
  intro t T φ
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=m*t)
    (f:=fun x:ℝ=>R (x,φ)) (fun s S=>by
      rw [uIoc_of_le T.1] at S
      rw [Real.norm_eq_abs]
      exact (L s ⟨S.1.le,S.2.trans T.2⟩ φ).trans (mul_le_mul_of_nonneg_left S.2 M))
  unfold anchoredRegularPhysicalPrimitive
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg T.1] at I
  exact I.trans_eq (by ring)

#print axioms actual_regular_primitive_quadratic_rim_bound
end AdS4CFT3.DiskQES.Angular
