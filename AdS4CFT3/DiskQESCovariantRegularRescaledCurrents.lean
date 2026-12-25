import AdS4CFT3.DiskQESCovariantRegularTwoNormalTraces

/-! # Actual rescaled covariant momenta, regular at the UV rim

The nonlinear currents t²J and the scaled explicit height force
have no UV coordinate pole. Finite weighted energy forces the
four representative normal slopes to vanish at the rim, so
the determinant there is exactly one. These regular rescaled
currents retain the full Lorentzian determinant and mixed
spatial/temporal minor, and vanish at the true UV endpoint.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def rescaledSpatialR (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  spatialConjugateMomentumR x.1 (H x) (P x) (Q x) (R x) (A x)
def rescaledSpatialA (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  spatialConjugateMomentumA x.1 (H x) (P x) (Q x) (R x) (A x)
def rescaledTemporalR (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  redshift (H x)*temporalMatrixRadial x.1 (P x) (Q x) (R x) (A x)/
    sqrt (regularTemporalDeterminant H P Q R A x)
def rescaledTemporalA (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  redshift (H x)*temporalMatrixAngular x.1 (P x) (Q x) (R x) (A x)/
    sqrt (regularTemporalDeterminant H P Q R A x)
def rescaledHeightForce (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  explicitSpatialHeightForce x.1 (H x) (P x) (Q x) (R x) (A x)

theorem actual_regular_covariant_rim_det_one {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A) (φ : ℝ):
    regularTemporalDeterminant H P Q R A (0,φ)=1 := by
  obtain ⟨p,q,r,a,_,_⟩:=actual_regular_covariant_normal_traces H0 M
  unfold regularTemporalDeterminant determinant K minor ang
  simp [p φ,q φ,r φ,a φ]

theorem actual_regular_covariant_rescaled_rim_zero {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A) (φ : ℝ):
    rescaledSpatialR H P Q R A (0,φ)=0 ∧ rescaledSpatialA H P Q R A (0,φ)=0 ∧
      rescaledTemporalR H P Q R A (0,φ)=0 ∧ rescaledTemporalA H P Q R A (0,φ)=0 ∧
      rescaledHeightForce H P Q R A (0,φ)=0 := by
  obtain ⟨p,q,r,a,_,_⟩:=actual_regular_covariant_normal_traces H0 M
  unfold rescaledSpatialR rescaledSpatialA rescaledTemporalR rescaledTemporalA rescaledHeightForce
    spatialConjugateMomentumR spatialConjugateMomentumA explicitSpatialHeightForce temporalQuadratic
    temporalMatrixRadial temporalMatrixAngular temporal11 temporal12 temporal22 K minor
  simp [p φ,q φ,r φ,a φ]

theorem regular_covariant_det_contDiffAt_of_ang_ne {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert}
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {x : ℝ×ℝ} (T : ang x.1 ≠ 0):
    ContDiffAt ℝ 3 (regularTemporalDeterminant H P Q R A) x := by
  have H0:ContDiffAt ℝ 3 (fun x=>redshift (H x)) x:=by unfold redshift;exact (M.heightSmooth.contDiffAt.neg.exp).pow 2
  have V:ContDiffAt ℝ 3 (fun x:ℝ×ℝ=>ang x.1) x:=by unfold ang;fun_prop
  have P0:=M.spatialRadialSmooth.contDiffAt (x:=x)
  have Q0:=M.spatialAngularSmooth.contDiffAt (x:=x)
  have R0:=M.temporalRadialSmooth.contDiffAt (x:=x)
  have A0:=M.temporalAngularSmooth.contDiffAt (x:=x)
  have K1:ContDiffAt ℝ 3 (fun x=>K x.1 (P x) (Q x)) x:=by
    unfold K;exact (V.mul (P0.pow 2)).add ((Q0.pow 2).div V T)
  have K2:ContDiffAt ℝ 3 (fun x=>K x.1 (R x) (A x)) x:=by
    unfold K;exact (V.mul (R0.pow 2)).add ((A0.pow 2).div V T)
  have B:ContDiffAt ℝ 3 (fun x=>minor (P x) (Q x) (R x) (A x)) x:=(P0.mul A0).sub (Q0.mul R0)
  unfold regularTemporalDeterminant determinant
  exact ((contDiffAt_const.add K1).sub (H0.mul K2)).sub (H0.mul (B.pow 2))

set_option maxHeartbeats 500000 in
theorem regular_covariant_rescaled_currents_contDiffAt {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert}
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {x : ℝ×ℝ} (T : ang x.1 ≠ 0) (D0 : 0<regularTemporalDeterminant H P Q R A x):
    ContDiffAt ℝ 3 (rescaledSpatialR H P Q R A) x ∧
    ContDiffAt ℝ 3 (rescaledSpatialA H P Q R A) x ∧
    ContDiffAt ℝ 3 (rescaledTemporalR H P Q R A) x ∧
    ContDiffAt ℝ 3 (rescaledTemporalA H P Q R A) x ∧
    ContDiffAt ℝ 3 (rescaledHeightForce H P Q R A) x := by
  have D:=regular_covariant_det_contDiffAt_of_ang_ne M T
  have J:ContDiffAt ℝ 3 (fun x:ℝ×ℝ=>sqrt (regularTemporalDeterminant H P Q R A x)) x:=D.sqrt D0.ne'
  have J0:sqrt (regularTemporalDeterminant H P Q R A x)≠0:=(sqrt_pos.mpr D0).ne'
  have H0:ContDiffAt ℝ 3 (fun x=>redshift (H x)) x:=by unfold redshift;exact (M.heightSmooth.contDiffAt.neg.exp).pow 2
  have V:ContDiffAt ℝ 3 (fun x:ℝ×ℝ=>ang x.1) x:=by unfold ang;fun_prop
  have P0:=M.spatialRadialSmooth.contDiffAt (x:=x)
  have Q0:=M.spatialAngularSmooth.contDiffAt (x:=x)
  have R0:=M.temporalRadialSmooth.contDiffAt (x:=x)
  have A0:=M.temporalAngularSmooth.contDiffAt (x:=x)
  have E:ContDiffAt ℝ 3 (fun x=>minor (P x) (Q x) (R x) (A x)) x:=(P0.mul A0).sub (Q0.mul R0)
  have F:ContDiffAt ℝ 3 (fun x=>temporalQuadratic x.1 (P x) (Q x) (R x) (A x)) x:=by
    unfold temporalQuadratic K
    exact ((V.mul (R0.pow 2)).add ((A0.pow 2).div V T)).add (E.pow 2)
  have SR:ContDiffAt ℝ 3 (rescaledSpatialR H P Q R A) x:=
    ((V.mul P0).sub ((H0.mul A0).mul E)).div J J0
  have SA:ContDiffAt ℝ 3 (rescaledSpatialA H P Q R A) x:=
    ((Q0.div V T).add ((H0.mul R0).mul E)).div J J0
  have TR:ContDiffAt ℝ 3 (fun x=>temporalMatrixRadial x.1 (P x) (Q x) (R x) (A x)) x:=by
    unfold temporalMatrixRadial temporal11 temporal12
    exact ((V.add (Q0.pow 2)).mul R0).add ((P0.neg.mul Q0).mul A0)
  have TA:ContDiffAt ℝ 3 (fun x=>temporalMatrixAngular x.1 (P x) (Q x) (R x) (A x)) x:=by
    unfold temporalMatrixAngular temporal22 temporal12
    exact ((P0.neg.mul Q0).mul R0).add (((contDiffAt_const.div V T).add (P0.pow 2)).mul A0)
  exact ⟨SR,SA,(H0.mul TR).div J J0,(H0.mul TA).div J J0,(H0.mul F).div J J0⟩

theorem regular_covariant_currents_rescale_exact (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):
    regularSpatialMomentumR H P Q R A x=rescaledSpatialR H P Q R A x/x.1^2 ∧
    regularSpatialMomentumA H P Q R A x=rescaledSpatialA H P Q R A x/x.1^2 ∧
    regularTemporalMomentumR H P Q R A x=rescaledTemporalR H P Q R A x/x.1^2 ∧
    regularTemporalMomentumA H P Q R A x=rescaledTemporalA H P Q R A x/x.1^2 ∧
    regularSpatialHeightForce H P Q R A x=rescaledHeightForce H P Q R A x/x.1^2 := by
  refine ⟨rfl,rfl,?_,?_,rfl⟩
  · unfold regularTemporalMomentumR rescaledTemporalR;ring
  · unfold regularTemporalMomentumA rescaledTemporalA;ring

#print axioms regular_covariant_rescaled_currents_contDiffAt
#print axioms actual_regular_covariant_rescaled_rim_zero
end AdS4CFT3.DiskQES.Covariant
