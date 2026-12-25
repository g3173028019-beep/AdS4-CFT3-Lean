import AdS4CFT3.DiskQESDipolePhysicalEntropy

/-!
# Exceptional dipole weak stationarity with genuine finite energy

The energy density need not vanish at the axis; the physical
current does, and the actual test height has finite endpoint
limits. Thus the normalized dipole Green solution has zero
boundary work in the integrated Jacobi identity, including the
noncompact weighted dipole correction. The weak pair is bounded
by half the sum of the two true finite energies.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic AnnularRT

def responsePair (j η : ℝ→ℝ) (t : ℝ) :=
  radialWeight t*deriv (response j) t*deriv η t+angularWeight t*response j t*η t

theorem dipole_weighted_axis_flux_zero {j : ℝ→ℝ} (S : EndpointDipoleSource j):
    Tendsto (responseFlux j) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C:Continuous axisMode:=by unfold axisMode;fun_prop
  have H:=C.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Iio (1:ℝ))
  have Z:axisMode 1=0:=by simp [axisMode]
  rw [Z] at H
  have L:=(dipole_weighted_axis_flux_scaled S).mul H;rw [mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t T
  exact div_mul_cancel₀ _ (axis_positive ⟨T.1.le,T.2⟩).ne'

theorem dipole_weak_response_source {j η : ℝ→ℝ} (S : EndpointDipoleSource j)
    (H : ∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ η t)
    (UV : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0)) {axis : ℝ} (IR : Tendsto η (𝓝[<] (1:ℝ)) (𝓝 axis))
    (I : IntervalIntegrable (responsePair j η) volume 0 1)
    (J0 : IntervalIntegrable (fun t=>j t*η t) volume 0 1):
    (∫t in (0:ℝ)..1,responsePair j η t)+(∫t in (0:ℝ)..1,j t*η t)=0 := by
  have A:=(dipole_weighted_rim_flux S).mul UV;rw [mul_zero] at A
  have B:=(dipole_weighted_axis_flux_zero S).mul IR;rw [zero_mul] at B
  have D (t:ℝ) (T:t∈Ioo (0:ℝ) 1):HasDerivAt (fun x=>responseFlux j x*η x)
      (responsePair j η t+j t*η t) t:=by
    apply ((dipole_response_flux_d (endpoint_dipole_split S) T).fun_mul (H t T).hasDerivAt).congr_deriv
    unfold responsePair;rw [dipole_response_current (endpoint_dipole_split S) T];ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (0:ℝ)<1) D (I.add J0) A B
  rwa [intervalIntegral.integral_add I J0,sub_zero] at E

theorem dipole_response_pair_bound {j k : ℝ→ℝ} (J : EndpointDipoleSource j) (K : EndpointDipoleSource k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ‖responsePair j (response k) t‖≤(responseEnergy j t+responseEnergy k t)/2 := by
  have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
  have A:=mul_nonneg P (sq_nonneg (responseSlope j t+responseSlope k t))
  have B:=mul_nonneg W (sq_nonneg (response j t+response k t))
  have C:=mul_nonneg P (sq_nonneg (responseSlope j t-responseSlope k t))
  have D:=mul_nonneg W (sq_nonneg (response j t-response k t))
  rw [Real.norm_eq_abs,abs_le]
  unfold responsePair responseEnergy
  rw [(dipole_response_deriv (endpoint_dipole_split J) T).deriv,
    (dipole_response_deriv (endpoint_dipole_split K) T).deriv]
  constructor <;>nlinarith only [A,B,C,D]

theorem dipole_response_pair_integrable {j k : ℝ→ℝ} (J : EndpointDipoleSource j) (K : EndpointDipoleSource k)
    (MJ : Measurable j) (MK : Measurable k):
    IntervalIntegrable (responsePair j (response k)) volume 0 1 := by
  obtain ⟨A,B⟩:=measurable_dipole_response MJ
  obtain ⟨C,D⟩:=measurable_dipole_response MK
  have P:Measurable radialWeight:=by unfold radialWeight ang;fun_prop
  have W:Measurable angularWeight:=by unfold angularWeight ang;fun_prop
  have E:Measurable (fun t=>radialWeight t*responseSlope j t*responseSlope k t+
      angularWeight t*response j t*response k t):=by fun_prop
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have H:AEMeasurable (responsePair j (response k)) μ:=by
    apply E.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
    unfold responsePair;rw [(dipole_response_deriv (endpoint_dipole_split J) T).deriv,
      (dipole_response_deriv (endpoint_dipole_split K) T).deriv]
  have V:IntervalIntegrable (fun t=>(responseEnergy j t+responseEnergy k t)/2) volume 0 1:=
    ((dipole_weighted_energy_integrable J).add (dipole_weighted_energy_integrable K)).div_const 2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at V ⊢
  apply V.mono' H.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  exact dipole_response_pair_bound J K T

theorem dipole_source_pair_integrable {j k : ℝ→ℝ} (J : Angular.InteriorSource j) (K : EndpointDipoleSource k):
    IntervalIntegrable (fun t=>j t*response k t) volume 0 1 :=
  (J.continuous.continuousOn.mul (dipole_weighted_response_closed_cont K)).intervalIntegrable_of_Icc zero_le_one

theorem dipole_neg_response_pair_integrable {j k : ℝ→ℝ} (J : EndpointDipoleSource j)
    (K : EndpointDipoleSource k) (MJ : Measurable j) (MK : Measurable k):
    IntervalIntegrable (responsePair j (fun t=> -response k t)) volume 0 1 := by
  have E:responsePair j (fun t=> -response k t)=fun t=> -responsePair j (response k) t:=by
    funext t;unfold responsePair
    rw [show deriv (fun t=> -response k t) t= -deriv (response k) t from deriv.neg];ring
  rw [E];exact (dipole_response_pair_integrable J K MJ MK).neg

theorem dipole_neg_source_pair_integrable {j k : ℝ→ℝ} (J : Angular.InteriorSource j) (K : EndpointDipoleSource k):
    IntervalIntegrable (fun t=>j t*(-response k t)) volume 0 1 := by
  simpa only [mul_neg,Pi.neg_def] using (dipole_source_pair_integrable J K).neg

#print axioms dipole_weak_response_source
#print axioms dipole_response_pair_integrable
end AdS4CFT3.DiskQES.Dipole
