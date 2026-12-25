import AdS4CFT3.DiskQESAngularRegularUVMeanHeightResponse

/-! # Actual nonuniform regular optimal disk's global boundary response

All regularity-to-compatibility, strong Euler and derived cubic rim
steps are combined for the actual optimal independent affine state.
The exact proper normalizable coefficient of its real reconstructed
nonuniform graph, averaged around the actual circle, is
−ε/3 times the integrated physical circular mean force. This is
a direct physical readout of a regular optimal inverse; neither
boundary derivative coefficients nor a linearized graph are supplied.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regular_optimum_mean_normalizable_uv_response {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {F : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 2 F) (PF : CirclePeriodicGraph (compactChartGraph F)) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C.continuous) eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C.continuous) eps k→
      actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    (I : PhysicalDualInverseIntegrable j) (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] A):
    Tendsto (fun t=>prescribedCircularMean (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2) t/t^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(eps/3)*(∫t in (0:ℝ)..1,prescribedCircularMean F t))) := by
  let u:=actualWeakDualIntegrableInverse j I
  obtain ⟨δ,D,B⟩:=actual_regular_integrable_inverse_uniform_gap I G CR.continuous (CA.of_le (by decide)) PR PA RR RA
  have X:=actual_regular_uniform_gap_integrable_inverse_eq j I D B
  have Y:RegularInversePhysicalSlopeModel (actualWeakDualInverseGradient j D B) R A:=by
    rw [←X] at RR RA
    exact ⟨CR.of_le (by decide),CA.of_le (by decide),PR,PA,
      fun t T φ=>actual_regular_optimal_inverse_curl_zero_closed H P _ eps j J M D B CR CA PR PA RR RA T φ,RR,RA⟩
  have S:RegularInversePhysicalSlopeModel u R A:=by unfold u;rw [←X];exact Y
  have L:=fun t T φ Q=>actual_regular_optimum_strong_euler_interior H P C PF eps j J M I G CR CA PR PA RR RA (t:=t) (φ:=φ) T Q
  have Z0:∀φ∈Ioo (0:ℝ) (2*π),compactChartPartialR R (0,φ)=0:=by
    intro φ Q
    apply actual_regular_strong_euler_radial_linear_rim_zero S (CR.of_le (by decide)) (CA.of_le (by decide)) C.continuous eps φ
    intro t T
    exact L t ⟨T.1,T.2.trans (by norm_num)⟩ φ Q
  have CC:Continuous (fun φ:ℝ=>compactChartPartialR R (0,φ)):=
    (actual_chart_partial_continuous_of_c1 S.radialSmooth).1.comp (continuous_const.prodMk continuous_id)
  have K:IsClosed {φ:ℝ | compactChartPartialR R (0,φ)=0}:=isClosed_eq CC continuous_const
  have U:closure (Ioo (0:ℝ) (2*π))⊆{φ:ℝ|compactChartPartialR R (0,φ)=0}:=closure_minimal Z0 K
  rw [closure_Ioo (ne_of_lt two_pi_pos)] at U
  have Z:∀φ,compactChartPartialR R (0,φ)=0:=by
    intro φ
    obtain ⟨n,N,_⟩:=existsUnique_add_zsmul_mem_Ioc two_pi_pos φ (0:ℝ)
    have N0:φ+n • (2*π)∈Icc (0:ℝ) (2*π):=Ioc_subset_Icc_self (by simpa only [zero_add] using N)
    have Q:Function.Periodic (fun θ:ℝ=>compactChartPartialR R (0,θ)) (2*π):=
      fun θ=>regular_radial_partial_periodic S.radialSmooth PR 0 θ
    exact ((Q.zsmul n) φ).symm.trans (U N0)
  exact actual_regular_qes_mean_normalizable_height_response S CR CA Z C.continuous eps L

#print axioms actual_regular_optimum_mean_normalizable_uv_response
end AdS4CFT3.DiskQES.Angular
