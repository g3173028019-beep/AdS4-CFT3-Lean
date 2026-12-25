import AdS4CFT3.DiskQESAngularRegularInverseStrongFluxWork

/-! # Compactly localized exact strong Euler Green identity

For arbitrary regular localized chart momenta J,K the established
full actual curl Green identity applied to (K,−J) is the exact
ordinary divergence Green formula. This retains the original
physical chart measure and genuine periodic test space, permitting
compact cutoff tests of the strong Euler residual itself.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def regularChartMomentumDivergence (J K : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  compactChartPartialR J x+compactChartPartialA K x

theorem regular_chart_momentum_div_contDiff {J K : ℝ×ℝ→ℝ}
    (CJ : ContDiff ℝ 3 J) (CK : ContDiff ℝ 3 K):
    ContDiff ℝ 2 (regularChartMomentumDivergence J K) := by
  have U:ContDiff ℝ 2 (fderiv ℝ J):=CJ.fderiv_right (m:=2) (by decide)
  have V:ContDiff ℝ 2 (fderiv ℝ K):=CK.fderiv_right (m:=2) (by decide)
  unfold regularChartMomentumDivergence compactChartPartialR compactChartPartialA
  exact (U.clm_apply contDiff_const).add (V.clm_apply contDiff_const)

theorem regular_chart_momentum_div_periodic {J K : ℝ×ℝ→ℝ}
    (CJ : ContDiff ℝ 3 J) (CK : ContDiff ℝ 3 K)
    (PJ : CirclePeriodicGraph (compactChartGraph J)) (PK : CirclePeriodicGraph (compactChartGraph K)):
    CirclePeriodicGraph (compactChartGraph (regularChartMomentumDivergence J K)) := by
  intro t φ
  change compactChartPartialR J (t,φ+2*π)+compactChartPartialA K (t,φ+2*π)=
    compactChartPartialR J (t,φ)+compactChartPartialA K (t,φ)
  rw [←compact_chart_radial_eq (CJ.of_le (by decide)),←compact_chart_radial_eq (CJ.of_le (by decide)),
    ←compact_chart_angular_eq (CK.of_le (by decide)),←compact_chart_angular_eq (CK.of_le (by decide)),
    smooth_compact_graph_radial_periodic PJ,smooth_compact_graph_angular_periodic (CK.of_le (by decide)) PK]

theorem actual_regular_momentum_divergence_green {J K ψ : ℝ×ℝ→ℝ}
    (CJ : ContDiff ℝ 1 J) (CK : ContDiff ℝ 1 K) (D : ContDiff ℝ 1 ψ)
    (PK : CirclePeriodicGraph (compactChartGraph K)) (Q : CirclePeriodicGraph (compactChartGraph ψ))
    (L : ∀φ,ψ (0,φ)=0) (T : ∀φ,ψ (1,φ)=0):
    (∫x,J x*compactChartPartialR ψ x+K x*compactChartPartialA ψ x ∂diskMeasure)=
      -∫x,regularChartMomentumDivergence J K x*ψ x ∂diskMeasure := by
  have B:=actual_regular_inverse_curl_green_full CK CJ.neg D PK Q L T
  have E:∀x:ℝ×ℝ,compactChartPartialR (fun y=> -J y) x= -compactChartPartialR J x:=by
    intro x
    rw [←actual_chart_radial_partial_of_c1 CJ.neg x]
    have U:deriv (fun t=> -J (t,x.2)) x.1= -compactChartPartialR J x:=
      (actual_chart_radial_hasDerivAt CJ x.1 x.2).neg.deriv
    exact U
  have X:(∫x,K x*compactChartPartialA ψ x-(-J x)*compactChartPartialR ψ x ∂diskMeasure)=
      ∫x,J x*compactChartPartialR ψ x+K x*compactChartPartialA ψ x ∂diskMeasure:=by
    apply integral_congr_ae;exact ae_of_all _ fun x=>by ring
  rw [X] at B
  rw [B,←integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    change (compactChartPartialR (fun y=> -J y) x-compactChartPartialA K x)*ψ x=
      -( (compactChartPartialR J x+compactChartPartialA K x)*ψ x)
    rw [E x]
    ring

#print axioms actual_regular_momentum_divergence_green
end AdS4CFT3.DiskQES.Angular
