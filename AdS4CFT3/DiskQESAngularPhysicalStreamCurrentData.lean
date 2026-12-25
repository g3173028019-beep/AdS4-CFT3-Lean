import AdS4CFT3.DiskQESAngularPhysicalStreamCurrentWeights
import AdS4CFT3.DiskQESAngularDualMinimumCompactCurlTest

/-!
# Actual compact C² stream functions supply the complete physical current test data
Every genuine compact-interior periodic C² stream has
real C¹ currents and real continuous divergences with
support in the enlarged strip. The actual weighted
currents and divergence are L². Their weighted scaled
norm is bounded on the physical angular circle, and
their true divergence is zero. They therefore give
actual admissible signed variations of a uniformly
subcritical optimal dual current.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_compact_stream_radial_div_representative {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ):
    compactCurrentRadialDiv (compactStreamRadialCurrent ψ)=compactChartPartialR (compactChartPartialA ψ):=
  funext fun x=>actual_chart_radial_partial_of_c1 (smooth_compact_chart_partials_contDiff C).2 x

theorem actual_compact_stream_angular_div_representative {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ):
    compactCurrentAngularDiv (compactStreamAngularCurrent ψ)=-(compactChartPartialA (compactChartPartialR ψ)) := by
  funext x
  unfold compactCurrentAngularDiv compactStreamAngularCurrent
  change deriv (-(fun φ=>compactChartPartialR ψ (x.1,φ))) x.2=-(compactChartPartialA (compactChartPartialR ψ) x)
  rw [deriv.neg,actual_chart_angular_partial_of_c1 (smooth_compact_chart_partials_contDiff C).1]

theorem actual_compact_stream_div_support {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {x : ℝ×ℝ} (X : x.1∉Icc a b):
    compactCurrentRadialDiv (compactStreamRadialCurrent ψ) x=0 ∧
      compactCurrentAngularDiv (compactStreamAngularCurrent ψ) x=0 := by
  have R:(fun t=>compactStreamRadialCurrent ψ t x.2)=ᶠ[𝓝 x.1] fun _=>0:=by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds X] with t T
    exact (actual_compact_stream_fields_support C S (x:=(t,x.2)) T).1
  have A:compactStreamAngularCurrent ψ x.1=fun _=>0:=funext fun φ=>
    (actual_compact_stream_fields_support C S (x:=(x.1,φ)) X).2
  unfold compactCurrentRadialDiv compactCurrentAngularDiv
  rw [R.deriv_eq,A,deriv_const,deriv_const]
  exact ⟨rfl,rfl⟩

theorem actual_compact_stream_current_data {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ))
    {a₀ b₀ a b : ℝ} (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→ψ x=0):
    CompactPhysicalCurrentData a b (compactStreamRadialCurrent ψ) (compactStreamAngularCurrent ψ) := by
  obtain ⟨U,V⟩:=smooth_compact_chart_partials_contDiff C
  have E:∀t∉Ioo a b,t∉Icc a₀ b₀:=fun t X Y=>X ⟨L.trans_le Y.1,Y.2.trans_lt R⟩
  have D:Continuous (compactCurrentRadialDiv (compactStreamRadialCurrent ψ)):=by
    rw [actual_compact_stream_radial_div_representative C]
    exact (actual_chart_partial_continuous_of_c1 V).1
  have K:Continuous (compactCurrentAngularDiv (compactStreamAngularCurrent ψ)):=by
    rw [actual_compact_stream_angular_div_representative C]
    exact (actual_chart_partial_continuous_of_c1 U).2.neg
  obtain ⟨MR,MA⟩:=actual_compact_stream_weighted_memLp C (A.trans L) (R.trans B) S
  refine ⟨A,O,B,?_,?_,D,K,actual_compact_stream_current_periodic C P,?_,?_,?_,?_,MR,MA,?_,?_⟩
  · intro t φ
    exact ((V.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const φ))) t
  · intro t φ
    exact (((U.neg.differentiable (by norm_num)).comp ((differentiable_const t).prodMk differentiable_id))) φ
  · intro t T φ
    exact (actual_compact_stream_fields_support C S (x:=(t,φ)) (E t T)).1
  · intro t T φ
    exact (actual_compact_stream_fields_support C S (x:=(t,φ)) (E t T)).2
  · intro x X
    exact (actual_compact_stream_div_support C S (E x.1 X)).1
  · intro x X
    exact (actual_compact_stream_div_support C S (E x.1 X)).2
  · exact actual_compact_chart_continuous_support_memLp D (fun x X=>(actual_compact_stream_div_support C S X).1)
  · exact actual_compact_chart_continuous_support_memLp K (fun x X=>(actual_compact_stream_div_support C S X).2)

theorem actual_compact_stream_scaled_bounded {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) {a₀ b₀ a b : ℝ}
    (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→ψ x=0):
    let j:=compactPhysicalDualCurrent (actual_compact_stream_current_data C P A L B R O S)
    ∃M,boundedScaledDualVariation j M := by
  dsimp only
  let j:=compactPhysicalDualCurrent (actual_compact_stream_current_data C P A L B R O S)
  obtain ⟨U,V⟩:=actual_compact_stream_weighted_contDiff C (A.trans L) (R.trans B) S
  obtain ⟨mR,HR⟩:=(isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn U.continuous.continuousOn
  obtain ⟨mA,HA⟩:=(isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn V.continuous.continuousOn
  let m:=max 0 mR+max 0 mA
  have M0:0≤m:=by unfold m;positivity
  refine ⟨m,M0,?_⟩
  obtain ⟨R0,A0⟩:=actual_compact_physical_dual_current_reps (actual_compact_stream_current_data C P A L B R O S)
  obtain ⟨P0,Q0⟩:=actual_compact_stream_weighted_representatives ψ
  filter_upwards [R0.trans P0.symm,A0.trans Q0.symm,ae_actual_depth,ae_actual_angular_chart] with x B0 C0 X Y
  change x.1^2*((j 0 x)^2+(j 1 x)^2)≤m^2
  rw [B0,C0]
  by_cases T:x.1∈Icc a₀ b₀
  · have RR:|compactStreamWeightedR ψ x|≤max 0 mR:=
      (by simpa only [Real.norm_eq_abs] using HR x ⟨T,Ioc_subset_Icc_self Y⟩ :
        |compactStreamWeightedR ψ x|≤mR).trans (le_max_right _ _)
    have AA:|compactStreamWeightedA ψ x|≤max 0 mA:=
      (by simpa only [Real.norm_eq_abs] using HA x ⟨T,Ioc_subset_Icc_self Y⟩ :
        |compactStreamWeightedA ψ x|≤mA).trans (le_max_right _ _)
    have K1:=pow_le_pow_left₀ (abs_nonneg _) RR 2
    have K2:=pow_le_pow_left₀ (abs_nonneg _) AA 2
    rw [sq_abs] at K1 K2
    have E:x.1^2≤1:=by nlinarith only [mul_nonneg X.1.le (sub_nonneg.mpr X.2.le)]
    calc
      _≤(compactStreamWeightedR ψ x)^2+(compactStreamWeightedA ψ x)^2:=by
        exact (mul_le_mul_of_nonneg_right E (by positivity)).trans_eq (one_mul _)
      _≤m^2:=by unfold m;nlinarith only [K1,K2,mul_nonneg (le_max_left 0 mR) (le_max_left 0 mA)]
  · obtain ⟨K1,K2⟩:=actual_compact_stream_weighted_support C S T
    rw [K1,K2]
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0),zero_add,mul_zero] using sq_nonneg m

#print axioms actual_compact_stream_current_data
#print axioms actual_compact_stream_scaled_bounded
end AdS4CFT3.DiskQES.Angular
