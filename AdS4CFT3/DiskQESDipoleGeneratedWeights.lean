import AdS4CFT3.DiskQESDipoleActualAxisSources
import AdS4CFT3.DiskQESAngularEndpointWeightedSource

/-!
# Genuine noncompact cubic forcing for the exceptional physical dipole

Interior continuity follows from the sourced Jacobi second-jet
formula; both generated profiles vanish at the UV rim; all four
actual branch products have finite true axis limits. This derives
the two split Green-source hypotheses from the leading compact
continuous source, without pretending that the exceptional first
harmonic uses the generic ±n normalization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Dipole
open AnnularRT Harmonic Renyi.Disk

theorem dipole_second_slope_continuous {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (deriv (responseSlope j)) t := by
  let f:=fun x:ℝ=>x*((response j x/x^3*x^2/(1-x^2)+x*j x+
    2*(responseSlope j x/x^2))/(1-x^2))
  have A:ContinuousAt (response j) t:=(dipole_response_deriv S T).continuousAt
  have B:ContinuousAt (responseSlope j) t:=(actual_dipole_slope_diff S T).continuousAt
  have C:=S.interiorContinuous.continuousAt (Ioo_mem_nhds T.1 T.2)
  have F:ContinuousAt f t:=by unfold f;fun_prop (disch:=first | exact T.1.ne' | exact pow_ne_zero _ T.1.ne' | exact (gap_positive ⟨T.1.le,T.2⟩).ne')
  apply F.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  unfold f
  exact ((div_eq_iff X.1.ne').mp (dipole_second_jet S X)).trans (mul_comm _ _)

theorem dipole_energy_slope_continuous {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (radialEnergySlope j) t ∧ ContinuousAt (angularEnergySlope j) t := by
  have A:ContinuousAt (response j) t:=(dipole_response_deriv S T).continuousAt
  have B:ContinuousAt (responseSlope j) t:=(actual_dipole_slope_diff S T).continuousAt
  have C:=dipole_second_slope_continuous S T
  have D:ContinuousAt ang t:=by unfold ang;fun_prop
  have X:ContinuousAt (fun x:ℝ=>x) t:=continuousAt_id
  constructor
  · exact ((X.const_mul (-2)).mul (B.pow 2)).add (((D.const_mul 2).mul B).mul C)
  · have E:=(((A.const_mul 2).mul B).mul D).add ((X.const_mul 2).mul (A.pow 2))
    exact E.div (D.pow 2) (pow_ne_zero _ (ang_pos T).ne')

theorem dipole_generated_continuous {j : ℝ→ℝ} (S : SplitDipoleSource j):
    ContinuousOn (generatedOne j) (Ioo 0 1) ∧ ContinuousOn (generatedThree j) (Ioo 0 1) := by
  have H (t : ℝ) (T : t∈Ioo (0:ℝ) 1):
      ContinuousAt (generatedOne j) t ∧ ContinuousAt (generatedThree j) t:=by
    have U:ContinuousAt (response j) t:=(dipole_response_deriv S T).continuousAt
    have V:ContinuousAt (responseSlope j) t:=(actual_dipole_slope_diff S T).continuousAt
    have C:=S.interiorContinuous.continuousAt (Ioo_mem_nhds T.1 T.2)
    have A:ContinuousAt (modeRadialEnergy (responseSlope j)) t:=(dipole_radial_energy_d S T).continuousAt
    have B:ContinuousAt (modeAngularEnergy 1 (response j)) t:=(dipole_angular_energy_d S T).continuousAt
    obtain ⟨A1,B1⟩:=dipole_energy_slope_continuous S T
    have P:ContinuousAt radialWeight t:=(dipole_radial_weight_deriv T).continuousAt
    have W:ContinuousAt angularWeight t:=by
      unfold angularWeight
      have D:ContinuousAt ang t:=by unfold ang;fun_prop
      have X:ContinuousAt (fun x:ℝ=>x^2) t:=continuousAt_id.pow 2
      exact continuousAt_const.div (X.mul D) (mul_ne_zero (pow_ne_zero 2 T.1.ne') (ang_pos T).ne')
    have Q1:ContinuousAt (angOne 1 (response j) (responseSlope j)) t:=
      (((W.const_mul 1).mul U).mul (A.add (B.const_mul 3))).div_const 8
    have Q3:ContinuousAt (angThree 1 (response j) (responseSlope j)) t:=
      (((W.const_mul 1).mul U).mul (A.sub B)).div_const 8
    have L0:=(W.mul U).add C
    have L1:=P.mul V
    have HF:=(((L0.mul ((A.const_mul 3).add B)).add
      (L1.mul ((A1.const_mul 3).add B1))).neg.div_const 8).add Q1
    have HG:=(((L0.mul (A.sub B)).add (L1.mul (A1.sub B1))).neg.div_const 8).add (Q3.const_mul 3)
    constructor
    · apply HF.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      exact (dipole_generated_source_jet S X).1
    · apply HG.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      exact (dipole_generated_source_jet S X).2
  exact ⟨fun t T=>(H t T).1.continuousWithinAt,fun t T=>(H t T).2.continuousWithinAt⟩

theorem dipole_generated_first_rim_weights {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Tendsto (fun t=>rimMode t*generatedOne j t) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun t=>axisMode t*generatedOne j t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have R:ContinuousAt rimMode 0:=(rim_deriv (show (0:ℝ)∈Ico 0 1 by norm_num)).continuousAt
  have A:=R.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have E:=dipole_generated_rim_zero J
  exact ⟨by simpa using A.mul E.1,by simpa using dipole_axis_mode_rim_one.mul E.1⟩

structure EndpointDipoleSource (j : ℝ→ℝ) : Prop where
  interior : ContinuousOn j (Ioo 0 1)
  rimRim : Tendsto (fun t=>rimMode t*j t) (𝓝[>] (0:ℝ)) (𝓝 0)
  axisRim : Tendsto (fun t=>axisMode t*j t) (𝓝[>] (0:ℝ)) (𝓝 0)
  rimAxis : ∃L:ℝ,Tendsto (fun t=>rimMode t*j t) (𝓝[<] (1:ℝ)) (𝓝 L)
  axisAxis : ∃L:ℝ,Tendsto (fun t=>axisMode t*j t) (𝓝[<] (1:ℝ)) (𝓝 L)

theorem endpoint_dipole_full_integrable {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    IntervalIntegrable (fun t=>rimMode t*j t) volume 0 1 ∧
      IntervalIntegrable (fun t=>axisMode t*j t) volume 0 1 := by
  obtain ⟨L,H⟩:=S.rimAxis
  obtain ⟨M,K⟩:=S.axisAxis
  constructor
  · apply Angular.finite_endpoint_integrable _ S.rimRim H
    exact fun t T=>(rim_deriv ⟨T.1.le,T.2⟩).continuousAt.continuousWithinAt.mul (S.interior t T)
  · apply Angular.finite_endpoint_integrable _ S.axisRim K
    exact fun t T=>(axis_deriv ⟨T.1.le,T.2⟩).continuousAt.continuousWithinAt.mul (S.interior t T)

theorem endpoint_dipole_split {j : ℝ→ℝ} (S : EndpointDipoleSource j):SplitDipoleSource j := by
  obtain ⟨A,B⟩:=endpoint_dipole_full_integrable S
  refine ⟨S.interior,?_,?_⟩
  · intro t T;apply A.mono_set
    rw [uIcc_of_le T.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl T.2.le
  · intro t T;apply B.mono_set
    rw [uIcc_of_le T.2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc T.1.le le_rfl

theorem dipole_actual_generated_endpoints {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    EndpointDipoleSource (generatedOne j) ∧ Angular.EndpointWeightedSource 3 (generatedThree j) := by
  obtain ⟨A,B⟩:=dipole_generated_continuous (compact_dipole_is_split J)
  obtain ⟨C,D⟩:=dipole_generated_first_rim_weights J
  obtain ⟨E,F⟩:=actual_dipole_first_axis_weights J
  obtain ⟨G,H⟩:=Angular.generated_weight_rim_zero (show 1<(3:ℝ) by norm_num) (dipole_generated_rim_zero J).2
  obtain ⟨K,L⟩:=actual_dipole_third_axis_weights J
  exact ⟨⟨A,C,D,⟨_,E⟩,⟨_,F⟩⟩,⟨B,G,H,K,L⟩⟩

theorem dipole_actual_generated_split {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    SplitDipoleSource (generatedOne j) ∧ Angular.SplitWeightedSource 3 (generatedThree j) := by
  obtain ⟨A,B⟩:=dipole_actual_generated_endpoints J
  exact ⟨endpoint_dipole_split A,Angular.endpoint_source_is_split B⟩

#print axioms dipole_actual_generated_split
end AdS4CFT3.DiskQES.Dipole
