import AdS4CFT3.DiskQESDipoleHarmonicWeakEntropy

/-!
# True cubic on-shell shape entropy of the exceptional dipole

The actual n=1 weak identity cancels the leading energy/source
term and the cross correction projected onto the true dipole
force. Its nonzero finite energy-density limit at the axis creates
no boundary work. The next shape entropy coefficient is the exact
negative radial quartic integral of the true leading response.
The first and third generated sources are the true noncompact
profiles of the actual geometric Euler expansion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic

theorem dipole_weighted_optimized_cubic_entropy {j k l : ℝ→ℝ}
    (J : Angular.InteriorSource j) (K : EndpointDipoleSource k) (L : Angular.EndpointWeightedSource 3 l)
    (MK : Measurable k) (ML : Measurable l):
    Tendsto (fun eps:ℝ=>(shapeEntropy j k l eps+eps*(∫x,fullQuad (leadingRadial j) (leadingAngular j) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫t in Ioo (0:ℝ) 1,harmonicQuartic 1 t (response j t) (deriv (response j) t)))) := by
  have S:=compact_dipole_endpoints J
  have MJ:=J.continuous.measurable
  obtain ⟨AP,AQ⟩:=measurable_dipole_jets MJ
  obtain ⟨AR,AS⟩:=dipole_correction_jets_measured MK ML
  obtain ⟨I,Q⟩:=dipole_measured_quad_quartic S MJ
  have K3:=dipole_correction_quad_measured K L MK ML
  have C:=full_cross_integrable AP.aemeasurable AQ.aemeasurable AR AS I K3
  have V:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (fun t=> -response k t) t:=
    fun t T=>(dipole_response_deriv (endpoint_dipole_split K) T).neg.differentiableAt
  have UV:Tendsto (fun t=> -response k t) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using (dipole_weighted_rim_height_zero K).neg
  have IR:Tendsto (fun t=> -response k t) (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa using (dipole_weighted_axis_height_zero K).neg
  have Mv:Measurable (fun t=> -response k t):=(measurable_dipole_response MK).1.neg
  have Mz:Measurable (fun t=> -Angular.response 3 l t):=(Angular.measurable_weighted_response 3 ML).neg
  have E:=dipole_projected_source_integrable J (dipole_weighted_response_closed_cont K).neg
    (Angular.weighted_response_closed_cont (by norm_num:1<(3:ℝ)) L).neg Mv Mz
  have weak3:=dipole_harmonic_weak_cancellation S V UV IR C E
    (dipole_neg_response_pair_integrable S K MJ MK) (dipole_neg_source_pair_integrable J K)
  have weak0:=dipole_weak_leading_shape J
  have H:=actual_stationary_source_shape_entropy AP.aemeasurable AQ.aemeasurable AR AS I K3 Q _ _ weak3 weak0
  have EQ:=full_harmonic_quartic (by norm_num : 0<(1:ℕ)) (u:=response j) (v:=deriv (response j)) Q
  norm_num only [Nat.cast_one] at EQ
  unfold leadingRadial leadingAngular at H
  rw [EQ] at H
  exact H

theorem actual_generated_dipole_cubic_entropy {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Tendsto (fun eps:ℝ=>(shapeEntropy j (generatedOne j) (generatedThree j) eps+
      eps*(∫x,fullQuad (leadingRadial j) (leadingAngular j) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫t in Ioo (0:ℝ) 1,harmonicQuartic 1 t (response j t) (deriv (response j) t)))) := by
  obtain ⟨K,L⟩:=dipole_actual_generated_endpoints J
  obtain ⟨MK,ML⟩:=measurable_dipole_generated J
  exact dipole_weighted_optimized_cubic_entropy J K L MK ML

#print axioms actual_generated_dipole_cubic_entropy
end AdS4CFT3.DiskQES.Dipole
