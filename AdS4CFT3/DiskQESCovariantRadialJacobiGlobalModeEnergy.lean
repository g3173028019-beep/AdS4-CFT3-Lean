import AdS4CFT3.DiskQESCovariantGlobalMeasuredC1Gluing
import AdS4CFT3.DiskQESAngularInfiniteCubicGlobalStrongModes
import AdS4CFT3.DiskQESAngularWeakModeRimAnchor

/-! # Global true C¹ coupled normal mode and physical finite energy

Apply the actual local Lorentzian nondegenerate normal
mode result on each physical radial exhaustion window,
then glue each of the two actual height representatives.
Both their full weighted radial and angular energies
are the literal finite measured gradient energies of
the original weak response, and each has the true cubic
squared UV bound and zero boundary height trace,
including the zero angular frequency.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem LocalActualNormalJacobiMode.measured_space_C1 {Fs Ft : RadialClosedHeight}
    {S : SmallActualCovariantRadialSolution Fs Ft} {u:SmallRadialWeakNormal S} {q:ℕ} {β r s:ℝ}
    (M:LocalActualNormalJacobiMode S u q β r s):
    LocalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) r s M.spaceHeight:=by
  refine ⟨M.spaceHeightContinuous,M.spaceHeightAE,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,M.spaceSlopeAE] with t T X
    rw [(M.spaceDerivative t T).deriv,X]
  · intro t T
    refine ⟨(M.spaceDerivative t T).differentiableAt,?_⟩
    apply (M.spaceSlopeContinuous.continuousAt (Icc_mem_nhds T.1 T.2)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact (M.spaceDerivative x X).deriv

theorem LocalActualNormalJacobiMode.measured_time_C1 {Fs Ft : RadialClosedHeight}
    {S : SmallActualCovariantRadialSolution Fs Ft} {u:SmallRadialWeakNormal S} {q:ℕ} {β r s:ℝ}
    (M:LocalActualNormalJacobiMode S u q β r s):
    LocalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) r s M.timeHeight:=by
  refine ⟨M.timeHeightContinuous,M.timeHeightAE,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,M.timeSlopeAE] with t T X
    rw [(M.timeDerivative t T).deriv,X]
  · intro t T
    refine ⟨(M.timeDerivative t T).differentiableAt,?_⟩
    apply (M.timeSlopeContinuous.continuousAt (Icc_mem_nhds T.1 T.2)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact (M.timeDerivative x X).deriv

theorem SmallActualCovariantRadialSolution.global_actual_normal_jacobi_height_mode {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0) (i:Fin 2) (q:ℕ) (β:ℝ):
    ∃v:ℝ→ℝ,GlobalMeasuredC1Mode (S.jacobiHeightMoment u i q β) (S.jacobiHeightRadialMoment u i q β) v := by
  apply global_measured_C1_mode_glue
  intro k
  obtain ⟨R,RS,T⟩:=physical_modal_window_contract k
  obtain ⟨M⟩:=S.local_actual_normal_jacobi_mode u F J E q β R RS T
  fin_cases i
  · exact ⟨M.spaceHeight,M.measured_space_C1⟩
  · exact ⟨M.timeHeight,M.measured_time_C1⟩

theorem SmallActualCovariantRadialSolution.global_actual_jacobi_height_mode_energy {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (i:Fin 2) (q:ℕ) (β:ℝ)
    {v:ℝ→ℝ} (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u i q β) (S.jacobiHeightRadialMoment u i q β) v):
    IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      (∀t∈Ioo (0:ℝ) (1/2),v t^2≤(2*π)*‖u i‖^2*(4/9)*t^3) ∧
      Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0):=by
  let H:=S.finite_graphs.1
  let P:=S.finite_graphs.2.2.1
  obtain ⟨R,A⟩:=actual_classical_representative_mode_energy H P (u i).2 q β V.measured V.derivative
  have H2:IntegrableOn (fun t=>(v t)^2) (Ioo (0:ℝ) 1) volume:=by
    apply (actual_cos_mode_L2 (Lp.memLp (S.normalHeightPair u i)) q β).congr
    filter_upwards [V.measured] with t T
    change v t=weakPointwiseCosMoment (S.normalHeightPair u i) q β t at T
    rw [T]
  have VC:ContinuousOn v (Ioo (0:ℝ) 1):=fun t T=>(V.C1 t T).1.continuousAt.continuousWithinAt
  have Z:=continuous_measured_mode_rim_bound H (periodic_gradient_closure_le H P (u i).2) q β VC V.measured
  exact ⟨R,A,H2,Z.1,Z.2⟩

theorem SmallActualCovariantRadialSolution.global_actual_state_jacobi_mode_energy {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F J:DiskGradientL2) (i:Fin 2) (q:ℕ) (β:ℝ):
    let u:=S.stateJacobiResponse F J
    ∃v:ℝ→ℝ,GlobalMeasuredC1Mode (S.jacobiHeightMoment u i q β) (S.jacobiHeightRadialMoment u i q β) v ∧
      IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      (∀t∈Ioo (0:ℝ) (1/2),v t^2≤(2*π)*‖u i‖^2*(4/9)*t^3) ∧
      Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0):=by
  dsimp only
  let u:=S.stateJacobiResponse F J
  have E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0:=by
    intro v
    change S.physicalJacobiPair (S.stateJacobiResponse F J) v+S.stateJacobiWork F J v=0
    rw [S.state_jacobi_physical_work,neg_add_cancel]
  obtain ⟨v,V⟩:=S.global_actual_normal_jacobi_height_mode u F J E i q β
  exact ⟨v,V,S.global_actual_jacobi_height_mode_energy u i q β V⟩

#print axioms SmallActualCovariantRadialSolution.global_actual_state_jacobi_mode_energy
end AdS4CFT3.DiskQES.Covariant
