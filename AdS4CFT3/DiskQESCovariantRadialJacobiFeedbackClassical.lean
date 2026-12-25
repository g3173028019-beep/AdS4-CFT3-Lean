import AdS4CFT3.DiskQESCovariantRadialJacobiModeStrongC2
import AdS4CFT3.DiskQESCovariantRadialJacobiPhysicalDepthUV
import AdS4CFT3.DiskQESCovariantRadialWeakJacobiFeedbackEquation

/-! # Physical strong and asymptotic generalized-entropy Jacobi response

The actual supplied measured state Hessian contributes to
both original unflipped physical normal equations. A weak
feedback solution is exactly the original physical area
response to its self-consistent effective force. Each mode
therefore has actual C¹ heights and finite normalizable UV
coefficients at physical fixed depth. If the effective
state moments are continuous the same actual mode is C²
and satisfies the pointwise original flux Euler equations.
This asserts neither general smoothness of state Hessians
nor nonlinear nonradial HRT existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.feedback_effective_physical_work {Fs Ft:RadialClosedHeight}
    (S:SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian)
    (F:DiskEnergyHilbert) (u:SmallRadialWeakNormal S)
    (E:∀v,S.generalizedJacobiPair K u v+inner ℝ F (S.normalHeightPair v)=0):
    let G:=F+K (S.normalHeightPair u)
    ∀v,S.physicalJacobiPair u v+S.stateJacobiWork (G 0) (G 1) v=0:=by
  intro G v
  have Q:=E v
  unfold SmallActualCovariantRadialSolution.generalizedJacobiPair at Q
  rw [←S.paired_state_height_work]
  dsimp only [G]
  rw [inner_add_left]
  linarith only [Q]

theorem SmallActualCovariantRadialSolution.feedback_actual_mode_strong_uv {Fs Ft:RadialClosedHeight}
    (S:SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian)
    (F:DiskEnergyHilbert) (u:SmallRadialWeakNormal S)
    (E:∀v,S.generalizedJacobiPair K u v+inner ℝ F (S.normalHeightPair v)=0)
    (q:ℕ) (β:ℝ) {f g:ℝ→ℝ}
    (FC:ContinuousOn f (Ioo (0:ℝ) 1)) (GC:ContinuousOn g (Ioo (0:ℝ) 1))
    (FA:weakPointwiseCosMoment ((F+K (S.normalHeightPair u)) 0) q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f)
    (GA:weakPointwiseCosMoment ((F+K (S.normalHeightPair u)) 1) q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g):
    ∃v w:ℝ→ℝ,∃p j:ℝ,
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v ∧
      GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w ∧
      ContDiffOn ℝ 2 v (Ioo (0:ℝ) 1) ∧ ContDiffOn ℝ 2 w (Ioo (0:ℝ) 1) ∧
      (∀t∈Ioo (0:ℝ) 1,HasDerivAt (S.classicalModeSpatialFlux v w)
        (S.classicalModeSpatialForce q v w t+f t) t ∧
        HasDerivAt (S.classicalModeTemporalFlux v w) (S.classicalModeTemporalForce q v w t+g t) t) ∧
      Tendsto (S.classicalModeSpatialFlux v w) (𝓝[>] (0:ℝ)) (𝓝 p) ∧
      Tendsto (S.classicalModeTemporalFlux v w) (𝓝[>] (0:ℝ)) (𝓝 j) ∧
      Tendsto (fun t=>S.fixedDepthRadiusVariation v t/(S.dimensionlessDepth t)^3) (𝓝[>] (0:ℝ)) (𝓝 (p/3)) ∧
      Tendsto (fun t=>S.fixedDepthTimeVariation v w t/(S.dimensionlessDepth t)^3) (𝓝[>] (0:ℝ)) (𝓝 (-j/3)):=by
  let G:=F+K (S.normalHeightPair u)
  have W:=S.feedback_effective_physical_work K F u E
  obtain ⟨v,V⟩:=S.global_actual_normal_jacobi_height_mode u (G 0) (G 1) W 0 q β
  obtain ⟨w,U⟩:=S.global_actual_normal_jacobi_height_mode u (G 0) (G 1) W 1 q β
  obtain ⟨V2,U2,D⟩:=S.classical_mode_strong_C2 u (G 0) (G 1) W q β V U FC GC FA GA
  obtain ⟨p,j,P,J,_,_,R,T⟩:=S.actual_mode_uv_normalizable_coefficients u (G 0) (G 1) W q β V U
  obtain ⟨A,B⟩:=S.actual_fixed_depth_uv_readout v w R T
  exact ⟨v,w,p,j,V,U,V2,U2,D,P,J,A,B⟩

#print axioms SmallActualCovariantRadialSolution.feedback_actual_mode_strong_uv
end AdS4CFT3.DiskQES.Covariant
