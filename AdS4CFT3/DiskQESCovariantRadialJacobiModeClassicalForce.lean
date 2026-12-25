import AdS4CFT3.DiskQESCovariantRadialJacobiAllModeUV

/-! # Literal classical lower-order forces of global coupled modes

The actual normalized spatial height column couples only
to the height and the two radial normal derivatives.
Together with the independently verified angular height
matrix, the true measured lower-order force moments are
exactly the classical expressions in the same global
actual C¹ height profiles. These expressions are
continuous in the physical interior, even though the
supplied measured state forcing need not be continuous.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_jacobi_height_column_zero (t h p a:ℝ) (x:ScaledNormalJet):
    radialScaledHessianPair t h p a x (scaledNormalBasis 0)=
      x 0*radialScaledHessianPair t h p a (scaledNormalBasis 0) (scaledNormalBasis 0)+
      x 1*radialScaledHessianPair t h p a (scaledNormalBasis 1) (scaledNormalBasis 0)+
      x 3*radialScaledHessianPair t h p a (scaledNormalBasis 3) (scaledNormalBasis 0):=by
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst scaledNormalBasis
  norm_num
  ring

def SmallActualCovariantRadialSolution.classicalModeRadialHeightForce {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v w:ℝ→ℝ) (t:ℝ):ℝ :=
  S.modeJacobiCoefficient 0 0 t*v t+
    sqrt (radialWeight t)*(S.modeJacobiCoefficient 1 0 t*deriv v t+
      S.modeJacobiCoefficient 3 0 t*deriv w t)

def SmallActualCovariantRadialSolution.classicalModeSpatialForce {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (q:ℕ) (v w:ℝ→ℝ) (t:ℝ):ℝ :=
  S.classicalModeRadialHeightForce v w t+S.classicalModeAngularHeightForce q 2 v w t

def SmallActualCovariantRadialSolution.classicalModeTemporalForce {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (q:ℕ) (v w:ℝ→ℝ) (t:ℝ):ℝ :=
  S.classicalModeAngularHeightForce q 4 v w t

theorem SmallActualCovariantRadialSolution.actual_classical_mode_radial_height_force_ae {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w):
    S.modeBasisCosMoment u q β 0=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] S.classicalModeRadialHeightForce v w:=by
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,V.measured,V.derivative,W.derivative] with t T H P A
  obtain ⟨X,Y,Z⟩:=S.jacobi_cos_moments_physical_components u q β t T
  unfold SmallActualCovariantRadialSolution.modeBasisCosMoment SmallActualCovariantRadialSolution.classicalModeRadialHeightForce
  rw [radial_jacobi_height_column_zero,X,Y,Z,←H,←P,←A,
    ←S.mode_jacobi_coefficient_exact 0 0 T,←S.mode_jacobi_coefficient_exact 1 0 T,
    ←S.mode_jacobi_coefficient_exact 3 0 T]
  ring

theorem SmallActualCovariantRadialSolution.actual_classical_mode_forces_ae {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w):
    (S.jacobiSpatialModeForce u q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] S.classicalModeSpatialForce q v w) ∧
    (S.jacobiTemporalModeForce u q β=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] S.classicalModeTemporalForce q v w):=by
  obtain ⟨A,B⟩:=S.actual_mode_angular_height_force_exact u q β V W
  refine ⟨?_,B⟩
  filter_upwards [A,S.actual_classical_mode_radial_height_force_ae u q β V W] with t X Y
  unfold SmallActualCovariantRadialSolution.classicalModeSpatialForce
  rw [X,Y]

theorem SmallActualCovariantRadialSolution.classical_mode_forces_continuous {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (q:ℕ) {v w:ℝ→ℝ}
    (V:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ v t ∧ ContinuousAt (deriv v) t)
    (W:∀t∈Ioo (0:ℝ) 1,DifferentiableAt ℝ w t ∧ ContinuousAt (deriv w) t):
    ContinuousOn (S.classicalModeSpatialForce q v w) (Ioo (0:ℝ) 1) ∧
    ContinuousOn (S.classicalModeTemporalForce q v w) (Ioo (0:ℝ) 1):=by
  have VC:ContinuousOn v (Ioo (0:ℝ) 1):=fun t T=>(V t T).1.continuousAt.continuousWithinAt
  have WC:ContinuousOn w (Ioo (0:ℝ) 1):=fun t T=>(W t T).1.continuousAt.continuousWithinAt
  have DV:ContinuousOn (deriv v) (Ioo (0:ℝ) 1):=fun t T=>(V t T).2.continuousWithinAt
  have DW:ContinuousOn (deriv w) (Ioo (0:ℝ) 1):=fun t T=>(W t T).2.continuousWithinAt
  have P:ContinuousOn radialWeight (Ioo (0:ℝ) 1):=fun t T=>(jacobi_radial_weight_d T).continuousAt.continuousWithinAt
  have A:ContinuousOn angularWeight (Ioo (0:ℝ) 1):=fun t T=>(jacobi_angular_weight_d T).continuousAt.continuousWithinAt
  have C (i j:Fin 5):ContinuousOn (S.modeJacobiCoefficient i j) (Ioo (0:ℝ) 1):=(S.mode_jacobi_coefficient_continuous i j).continuousOn
  have R:ContinuousOn (S.classicalModeRadialHeightForce v w) (Ioo (0:ℝ) 1):=
    ((C 0 0).mul VC).add (P.sqrt.mul (((C 1 0).mul DV).add ((C 3 0).mul DW)))
  have K (j:Fin 5):ContinuousOn (S.classicalModeAngularHeightForce q j v w) (Ioo (0:ℝ) 1):=
    (continuousOn_const.mul A).mul (((C 2 j).mul VC).add ((C 4 j).mul WC))
  exact ⟨R.add (K 2),K 4⟩

#print axioms SmallActualCovariantRadialSolution.actual_classical_mode_forces_ae
end AdS4CFT3.DiskQES.Covariant
