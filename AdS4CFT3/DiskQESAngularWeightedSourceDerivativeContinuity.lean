import AdS4CFT3.DiskQESAngularInfiniteWeightedCubicSourceJets

/-!
# Genuine joint continuity and angular periodicity of physical source jets
Compact-strip leading jet continuity gives joint local
continuity of all four weighted first and angle derivative
components on the open physical chart. Their actual cubic
derivative polynomial is jointly continuous. Hence the
actual angular derivative is continuous on every angular
slice, and admits a measurable representative on the full
physical product measure, with no hypothesis on values
outside the actual interior chart.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def openPhysicalDiskChart : Set (ℝ×ℝ):=Ioo 0 1 ×ˢ univ

theorem actual_weighted_leading_jets_continuous_at {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    ContinuousAt (fun y:ℝ×ℝ=>leadingWeightedR n α j y.1 y.2) x ∧
    ContinuousAt (fun y:ℝ×ℝ=>leadingWeightedA n α j y.1 y.2) x ∧
    ContinuousAt (fun y:ℝ×ℝ=>leadingWeightedRA n α j y.1 y.2) x ∧
    ContinuousAt (fun y:ℝ×ℝ=>leadingWeightedAA n α j y.1 y.2) x := by
  let b:=x.1/2
  let c:=(x.1+1)/2
  let d:=(x.1+3)/4
  have B:0<b:=by dsimp [b];linarith only [X.1]
  have BC:b≤c:=by dsimp [b,c];linarith
  have CD:c<d:=by dsimp [c,d];linarith only [X.2]
  have D:d<1:=by dsimp [d];linarith only [X.2]
  have L:b<x.1:=by dsimp [b];linarith only [X.1]
  have R:x.1<c:=by dsimp [c];linarith only [X.2]
  have N:Icc b c ×ˢ (univ:Set ℝ)∈𝓝 x:=prod_mem_nhds (Icc_mem_nhds L R) univ_mem
  obtain ⟨C1,C2,C3⟩:=actual_infinite_first_angular_jets_continuous_on_strip H α B BC CD D
  have C4:=actual_infinite_mixed_jet_continuous_on_strip H α B BC CD D
  have P:ContinuousAt (fun y:ℝ×ℝ=>sqrt (radialWeight y.1)) x:=
    (continuous_sqrt.continuousAt.comp (jacobi_radial_weight_d X).continuousAt).comp continuous_fst.continuousAt
  have W:ContinuousAt (fun y:ℝ×ℝ=>sqrt (angularWeight y.1)) x:=
    (continuous_sqrt.continuousAt.comp (jacobi_angular_weight_d X).continuousAt).comp continuous_fst.continuousAt
  exact ⟨P.mul (C1.continuousAt N),W.mul (C2.continuousAt N),P.mul (C4.continuousAt N),W.mul (C3.continuousAt N)⟩

theorem actual_cubic_weighted_derivative_continuous_on_chart {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ):
    ContinuousOn (actualAngularDerivative (cubicWeightedRadialSource (infiniteClosedGraph n α j))) openPhysicalDiskChart ∧
      ContinuousOn (actualAngularDerivative (cubicWeightedAngularSource (infiniteClosedGraph n α j))) openPhysicalDiskChart := by
  have H0:∀x∈openPhysicalDiskChart,ContinuousAt (fun y:ℝ×ℝ=>weightedCubicRDerivative y.1
      (leadingWeightedR n α j y.1 y.2) (leadingWeightedA n α j y.1 y.2)
      (leadingWeightedRA n α j y.1 y.2) (leadingWeightedAA n α j y.1 y.2)) x ∧
    ContinuousAt (fun y:ℝ×ℝ=>weightedCubicADerivative y.1
      (leadingWeightedR n α j y.1 y.2) (leadingWeightedA n α j y.1 y.2)
      (leadingWeightedRA n α j y.1 y.2) (leadingWeightedAA n α j y.1 y.2)) x:=by
    intro x X
    obtain ⟨R,A,RA,AA⟩:=actual_weighted_leading_jets_continuous_at H α X.1
    have C:ContinuousAt (fun y:ℝ×ℝ=>y.1) x:=continuous_fst.continuousAt
    constructor
    · unfold weightedCubicRDerivative
      exact (((C.pow 2).mul ((R.mul RA).add (A.mul AA))).mul R).add
        ((((C.pow 2).mul ((R.pow 2).add (A.pow 2))).div_const 2).mul RA)
    · unfold weightedCubicADerivative
      exact (((C.pow 2).mul ((R.mul RA).add (A.mul AA))).mul A).add
        ((((C.pow 2).mul ((R.pow 2).add (A.pow 2))).div_const 2).mul AA)
  constructor
  · intro x X
    apply ((H0 x X).1.continuousWithinAt).congr
    · intro y Y
      exact (actual_weighted_cubic_source_angular_derivatives H α Y.1 y.2).1.deriv
    · exact (actual_weighted_cubic_source_angular_derivatives H α X.1 x.2).1.deriv
  · intro x X
    apply ((H0 x X).2.continuousWithinAt).congr
    · intro y Y
      exact (actual_weighted_cubic_source_angular_derivatives H α Y.1 y.2).2.deriv
    · exact (actual_weighted_cubic_source_angular_derivatives H α X.1 x.2).2.deriv

theorem open_physical_chart_aemeasurable {f : ℝ×ℝ→ℝ} (C : ContinuousOn f openPhysicalDiskChart):
    AEMeasurable f diskMeasure := by
  classical
  let g:=openPhysicalDiskChart.piecewise f 0
  have G:Measurable g:=C.measurable_piecewise continuous_zero.continuousOn (measurableSet_Ioo.prod MeasurableSet.univ)
  apply G.aemeasurable.congr
  filter_upwards [ae_actual_depth] with x X
  simp [g,openPhysicalDiskChart,X]

theorem actual_cubic_weighted_source_angular_C1 {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContDiff ℝ 1 (fun φ=>cubicWeightedRadialSource (infiniteClosedGraph n α j) (t,φ)) ∧
    ContDiff ℝ 1 (fun φ=>cubicWeightedAngularSource (infiniteClosedGraph n α j) (t,φ)) := by
  obtain ⟨R,A⟩:=actual_cubic_weighted_derivative_continuous_on_chart H α
  constructor
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun φ=>(actual_weighted_cubic_source_angular_derivatives H α T φ).1.differentiableAt,?_⟩
    have C:Continuous (fun φ:ℝ=>(t,φ)):=continuous_const.prodMk continuous_id
    have E:ContinuousOn (fun φ=>actualAngularDerivative (cubicWeightedRadialSource (infiniteClosedGraph n α j)) (t,φ)) univ:=
      R.comp C.continuousOn (fun _ _=>⟨T,mem_univ _⟩)
    exact continuousOn_univ.mp E
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun φ=>(actual_weighted_cubic_source_angular_derivatives H α T φ).2.differentiableAt,?_⟩
    have C:Continuous (fun φ:ℝ=>(t,φ)):=continuous_const.prodMk continuous_id
    have E:ContinuousOn (fun φ=>actualAngularDerivative (cubicWeightedAngularSource (infiniteClosedGraph n α j)) (t,φ)) univ:=
      A.comp C.continuousOn (fun _ _=>⟨T,mem_univ _⟩)
    exact continuousOn_univ.mp E

theorem actual_cubic_weighted_source_periodic {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicWeightedRadialSource h (t,φ+2*π)=cubicWeightedRadialSource h (t,φ) ∧
      cubicWeightedAngularSource h (t,φ+2*π)=cubicWeightedAngularSource h (t,φ) := by
  have A:=periodic_graph_actual_angular_derivative H.jets P T φ
  have R:graphRadial h t (φ+2*π)=graphRadial h t φ:=by
    unfold graphRadial
    exact congrArg (fun f:ℝ→ℝ=>deriv f t) (funext fun x=>P x φ)
  constructor
  · unfold cubicWeightedRadialSource cubicWeakMultiplier physicalWeightedR fullQuad measuredGraphR measuredGraphA
    rw [R,A]
  · unfold cubicWeightedAngularSource cubicWeakMultiplier physicalWeightedA fullQuad measuredGraphR measuredGraphA
    rw [R,A]

#print axioms actual_cubic_weighted_derivative_continuous_on_chart
#print axioms actual_cubic_weighted_source_angular_C1
end AdS4CFT3.DiskQES.Angular
