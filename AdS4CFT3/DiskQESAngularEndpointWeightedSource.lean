import AdS4CFT3.DiskQESWeightedEndpointAnalysis
import AdS4CFT3.DiskQESAngularGeneratedSourceInterior
import AdS4CFT3.DiskQESAngularWeightedSourceCore

/-!
# The actual generated cubic forcing satisfies full weighted integrability

The actual generated noncompact n/3n profiles have continuous
interior values. Their four weighted Green products tend to
finite limits at the physical axis and vanish at the rim.
A continuity extension only at the measure-zero endpoints
then derives finite full interval integrals, which imply the
split weighted Green hypothesis. No endpoint source truncation
or extra integrability premise is imposed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

structure EndpointWeightedSource (n : ℝ) (j : ℝ→ℝ) : Prop where
  interior : ContinuousOn j (Ioo 0 1)
  anchorRim : Tendsto (fun t=>anchorMode n t*j t) (𝓝[>] (0:ℝ)) (𝓝 0)
  regularRim : Tendsto (fun t=>U n t*j t) (𝓝[>] (0:ℝ)) (𝓝 0)
  anchorAxis : ∃L:ℝ,Tendsto (fun t=>anchorMode n t*j t) (𝓝[<] (1:ℝ)) (𝓝 L)
  regularAxis : ∃L:ℝ,Tendsto (fun t=>U n t*j t) (𝓝[<] (1:ℝ)) (𝓝 L)

theorem endpoint_anchor_integrable {n : ℝ} {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    IntervalIntegrable (fun t=>anchorMode n t*j t) volume 0 1 := by
  obtain ⟨L,H⟩:=S.anchorAxis
  apply finite_endpoint_integrable _ S.anchorRim H
  exact (fun t T=>(anchor_deriv n T.1.le T.2).continuousAt.continuousWithinAt.mul (S.interior t T))

theorem endpoint_regular_integrable {n : ℝ} {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    IntervalIntegrable (fun t=>U n t*j t) volume 0 1 := by
  obtain ⟨L,H⟩:=S.regularAxis
  apply finite_endpoint_integrable _ S.regularRim H
  exact (fun t T=>(UD n T.1.le T.2).continuousAt.continuousWithinAt.mul (S.interior t T))

theorem endpoint_source_is_split {n : ℝ} {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    SplitWeightedSource n j := by
  refine ⟨S.interior,?_ ,?_⟩
  · intro t T
    apply (endpoint_anchor_integrable S).mono_set
    rw [uIcc_of_le T.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl T.2.le
  · intro t T
    apply (endpoint_regular_integrable S).mono_set
    rw [uIcc_of_le T.2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc T.1.le le_rfl

theorem generated_endpoint_weighted {n : ℝ} (N : 2≤n) {j : ℝ→ℝ} (J : InteriorSource j):
    EndpointWeightedSource n (generatedOne n j) ∧
      EndpointWeightedSource (3*n) (generatedThree n j) := by
  have N1:1<n:=by linarith only [N]
  have N3:1<3*n:=by linarith only [N]
  obtain ⟨A,B⟩:=generated_sources_continuous N1 J
  obtain ⟨C,D⟩:=generated_source_rim_zero N1 J
  obtain ⟨E,F⟩:=generated_weight_rim_zero N1 C
  obtain ⟨G,H⟩:=generated_weight_rim_zero N3 D
  obtain ⟨K,L⟩:=first_axis_weight_limits N J
  obtain ⟨Q,R⟩:=third_axis_weight_limits N1 J
  exact ⟨⟨A,E,F,K,L⟩,⟨B,G,H,Q,R⟩⟩

theorem actual_generated_split_sources {n : ℝ} (N : 2≤n) {j : ℝ→ℝ} (J : InteriorSource j):
    SplitWeightedSource n (generatedOne n j) ∧ SplitWeightedSource (3*n) (generatedThree n j) := by
  obtain ⟨A,B⟩:=generated_endpoint_weighted N J
  exact ⟨endpoint_source_is_split A,endpoint_source_is_split B⟩

#print axioms actual_generated_split_sources
end AdS4CFT3.DiskQES.Angular
