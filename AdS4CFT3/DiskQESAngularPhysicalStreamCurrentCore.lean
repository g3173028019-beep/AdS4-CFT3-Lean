import AdS4CFT3.DiskQESAngularSmoothCompactLinearFields
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Actual stream-function divergence-free current in the physical disk chart
For any genuine C² periodic compact chart stream ψ,
the actual physical unweighted current pair
J=∂φψ, K=−∂tψ obeys divergence exactly zero by
the real Fréchet second-derivative symmetry theorem.
Both components are true C¹ chart fields with compact
interior radial support inherited from the supplied
stream. This is the two-dimensional physical curl
test mechanism; no formal harmonic truncation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def compactStreamRadialCurrent (ψ : ℝ×ℝ→ℝ) (t φ : ℝ):ℝ:=compactChartPartialA ψ (t,φ)

def compactStreamAngularCurrent (ψ : ℝ×ℝ→ℝ) (t φ : ℝ):ℝ:=-compactChartPartialR ψ (t,φ)

theorem actual_compact_chart_mixed_partials_commute {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (x : ℝ×ℝ):
    compactChartPartialR (compactChartPartialA ψ) x=compactChartPartialA (compactChartPartialR ψ) x := by
  have D:ContDiff ℝ 1 (fderiv ℝ ψ):=C.fderiv_right (m:=1) (by decide)
  have A: DifferentiableAt ℝ (fderiv ℝ ψ) x:=D.differentiable (by norm_num) x
  have S:=(C.contDiffAt (x:=x)).isSymmSndFDerivAt (𝕜:=ℝ) (by norm_num : minSmoothness ℝ 2≤2)
  unfold compactChartPartialR compactChartPartialA
  rw [fderiv_clm_apply A (differentiableAt_const (c:=((0:ℝ),(1:ℝ)))),
      fderiv_clm_apply A (differentiableAt_const (c:=((1:ℝ),(0:ℝ))))]
  simp only [fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact S (1,0) (0,1)

theorem actual_compact_stream_divergence_zero {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ) (x : ℝ×ℝ):
    compactCurrentRadialDiv (compactStreamRadialCurrent ψ) x+
      compactCurrentAngularDiv (compactStreamAngularCurrent ψ) x=0 := by
  obtain ⟨R,A⟩:=smooth_compact_chart_partials_contDiff C
  unfold compactCurrentRadialDiv compactCurrentAngularDiv compactStreamRadialCurrent compactStreamAngularCurrent
  change deriv (fun t=>compactChartPartialA ψ (t,x.2)) x.1+deriv (-(fun φ=>compactChartPartialR ψ (x.1,φ))) x.2=0
  rw [deriv.neg,actual_chart_radial_partial_of_c1 A,actual_chart_angular_partial_of_c1 R,
    actual_compact_chart_mixed_partials_commute C]
  ring

theorem actual_compact_stream_fields_support {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {x : ℝ×ℝ} (X : x.1∉Icc a b):
    compactStreamRadialCurrent ψ x.1 x.2=0 ∧ compactStreamAngularCurrent ψ x.1 x.2=0 := by
  obtain ⟨R,T⟩:=compact_chart_derivatives_outside S (φ:=x.2) X
  rw [compact_chart_radial_eq C] at R
  rw [compact_chart_angular_eq C] at T
  unfold compactStreamRadialCurrent compactStreamAngularCurrent
  change compactChartPartialA ψ x=0 ∧ -compactChartPartialR ψ x=0
  exact ⟨T,by rw [R,neg_zero]⟩

theorem actual_compact_stream_current_periodic {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    (P : CirclePeriodicGraph (compactChartGraph ψ)) (t φ : ℝ):
    compactStreamAngularCurrent ψ t (φ+2*π)=compactStreamAngularCurrent ψ t φ := by
  unfold compactStreamAngularCurrent
  rw [←compact_chart_radial_eq C,←compact_chart_radial_eq C,smooth_compact_graph_radial_periodic P]

#print axioms actual_compact_stream_divergence_zero
end AdS4CFT3.DiskQES.Angular
