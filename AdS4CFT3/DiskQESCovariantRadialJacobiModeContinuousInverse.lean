import AdS4CFT3.DiskQESCovariantRadialJacobiModeKineticInverse

/-! # Continuous actual inverse radial slope map on every interior strip

All true kinetic matrix entries and height couplings are
continuous on compact physical depth intervals. The
verified strict negative determinant is nowhere zero
there. The exact Cramer inverse therefore maps continuous
height and flux representatives to continuous slope
representatives. This is the key nondegenerate local
regularity bridge even for measured L² state forcing.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.radial_kinetic_entry_continuous_on {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i j:Fin 5) {r s:ℝ} (R:0<r) (T:s<1):
    ContinuousOn (S.radialKineticEntry i j) (Icc r s):=by
  unfold SmallActualCovariantRadialSolution.radialKineticEntry
  have C:ContinuousOn radialWeight (Icc r s):=fun t X=>
    (jacobi_radial_weight_d ⟨R.trans_le X.1,X.2.trans_lt T⟩).continuousAt.continuousWithinAt
  exact C.mul (S.mode_jacobi_coefficient_continuous i j).continuousOn

theorem SmallActualCovariantRadialSolution.radial_kinetic_height_entry_continuous_on {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (j:Fin 5) {r s:ℝ} (R:0<r) (T:s<1):
    ContinuousOn (S.radialKineticHeightEntry j) (Icc r s):=by
  unfold SmallActualCovariantRadialSolution.radialKineticHeightEntry
  have C:ContinuousOn radialWeight (Icc r s):=fun t X=>
    (jacobi_radial_weight_d ⟨R.trans_le X.1,X.2.trans_lt T⟩).continuousAt.continuousWithinAt
  exact C.sqrt.mul (S.mode_jacobi_coefficient_continuous 0 j).continuousOn

theorem SmallActualCovariantRadialSolution.radial_height_slope_inverse_continuous_on {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (i:Fin 2) {r s:ℝ} (R:0<r) (T:s<1)
    {H P Q:ℝ→ℝ} (HC:ContinuousOn H (Icc r s)) (PC:ContinuousOn P (Icc r s)) (QC:ContinuousOn Q (Icc r s)):
    ContinuousOn (fun t=>S.radialHeightSlopeInverse i t (H t) (P t) (Q t)) (Icc r s):=by
  have A:=S.radial_kinetic_entry_continuous_on 1 1 R T
  have B:=S.radial_kinetic_entry_continuous_on 1 3 R T
  have C:=S.radial_kinetic_entry_continuous_on 3 3 R T
  have X:=S.radial_kinetic_height_entry_continuous_on 1 R T
  have Y:=S.radial_kinetic_height_entry_continuous_on 3 R T
  have D:ContinuousOn (fun t=>S.radialKineticEntry 1 1 t*S.radialKineticEntry 3 3 t-
      (S.radialKineticEntry 1 3 t)^2) (Icc r s):=(A.mul C).sub (B.pow 2)
  have N:∀t∈Icc r s,S.radialKineticEntry 1 1 t*S.radialKineticEntry 3 3 t-
      (S.radialKineticEntry 1 3 t)^2≠0:=fun t W=>
    (S.radial_kinetic_det_negative ⟨R.trans_le W.1,W.2.trans_lt T⟩).ne
  by_cases I:i=0
  · simp only [SmallActualCovariantRadialSolution.radialHeightSlopeInverse,I,ite_true,radialKineticInverseSpatial]
    exact (((PC.sub (X.mul HC)).mul C).sub (B.mul (QC.sub (Y.mul HC)))).div D N
  · simp only [SmallActualCovariantRadialSolution.radialHeightSlopeInverse,I,ite_false,radialKineticInverseTemporal]
    exact ((A.mul (QC.sub (Y.mul HC))).sub (B.mul (PC.sub (X.mul HC)))).div D N

#print axioms SmallActualCovariantRadialSolution.radial_height_slope_inverse_continuous_on
end AdS4CFT3.DiskQES.Covariant
