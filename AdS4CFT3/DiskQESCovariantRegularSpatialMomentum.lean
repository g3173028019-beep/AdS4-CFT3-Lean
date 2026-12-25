import AdS4CFT3.DiskQESCovariantPhysicalTwoNormalCutVariation

/-! # Actual regular covariant spatial normal currents and height force

The full Lorentzian determinant's spatial-normal momenta
contain both true mixed-minor terms, and the spatial height
force is αQ/(t²√D). Given the same actual C³ regular
two-normal chart representatives and positive interior D,
all three are C³ on the physical open disk and exactly
angular periodic. This is the genuine spatial Euler
structure, not the old static area momentum substituted
into a nonstatic surface.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

set_option maxHeartbeats 500000 in
theorem regular_covariant_spatial_currents_contDiffAt {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert}
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A)
    {x : ℝ×ℝ} (T : x.1∈Ioo (0:ℝ) 1):
    ContDiffAt ℝ 3 (regularSpatialMomentumR H P Q R A) x ∧
    ContDiffAt ℝ 3 (regularSpatialMomentumA H P Q R A) x ∧
    ContDiffAt ℝ 3 (regularSpatialHeightForce H P Q R A) x := by
  have D:=regular_temporal_chart_determinant_contDiffAt M T
  have J:ContDiffAt ℝ 3 (fun x:ℝ×ℝ=>sqrt (regularTemporalDeterminant H P Q R A x)) x:=
    D.sqrt (M.strictInterior x T).ne'
  have J0:sqrt (regularTemporalDeterminant H P Q R A x)≠0:=(sqrt_pos.mpr (M.strictInterior x T)).ne'
  have H0:ContDiffAt ℝ 3 (fun x=>redshift (H x)) x:=by unfold redshift;exact (M.heightSmooth.contDiffAt.neg.exp).pow 2
  have V:ContDiffAt ℝ 3 (fun x:ℝ×ℝ=>ang x.1) x:=by unfold ang;fun_prop
  have P0:=M.spatialRadialSmooth.contDiffAt (x:=x)
  have Q0:=M.spatialAngularSmooth.contDiffAt (x:=x)
  have R0:=M.temporalRadialSmooth.contDiffAt (x:=x)
  have A0:=M.temporalAngularSmooth.contDiffAt (x:=x)
  have E:ContDiffAt ℝ 3 (fun x=>minor (P x) (Q x) (R x) (A x)) x:=(P0.mul A0).sub (Q0.mul R0)
  have F:ContDiffAt ℝ 3 (fun x=>temporalQuadratic x.1 (P x) (Q x) (R x) (A x)) x:=by
    unfold temporalQuadratic K
    exact ((V.mul (R0.pow 2)).add ((A0.pow 2).div V (ang_pos T).ne')).add (E.pow 2)
  have SR:ContDiffAt ℝ 3 (fun x=>spatialConjugateMomentumR x.1 (H x) (P x) (Q x) (R x) (A x)) x:=
    ((V.mul P0).sub ((H0.mul A0).mul E)).div J J0
  have SA:ContDiffAt ℝ 3 (fun x=>spatialConjugateMomentumA x.1 (H x) (P x) (Q x) (R x) (A x)) x:=
    ((Q0.div V (ang_pos T).ne').add ((H0.mul R0).mul E)).div J J0
  have SH:ContDiffAt ℝ 3 (fun x=>explicitSpatialHeightForce x.1 (H x) (P x) (Q x) (R x) (A x)) x:=(H0.mul F).div J J0
  exact ⟨SR.div (contDiff_fst.contDiffAt.pow 2) (sq_pos_of_pos T.1).ne',
    SA.div (contDiff_fst.contDiffAt.pow 2) (sq_pos_of_pos T.1).ne',
    SH.div (contDiff_fst.contDiffAt.pow 2) (sq_pos_of_pos T.1).ne'⟩

theorem regular_covariant_spatial_currents_periodic {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert}
    {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A):
    CirclePeriodicGraph (compactChartGraph (regularSpatialMomentumR H P Q R A)) ∧
    CirclePeriodicGraph (compactChartGraph (regularSpatialMomentumA H P Q R A)) ∧
    CirclePeriodicGraph (compactChartGraph (regularSpatialHeightForce H P Q R A)) := by
  have E(t φ : ℝ):
      H (t,φ+2*π)=H (t,φ) ∧ P (t,φ+2*π)=P (t,φ) ∧ Q (t,φ+2*π)=Q (t,φ) ∧
      R (t,φ+2*π)=R (t,φ) ∧ A (t,φ+2*π)=A (t,φ):=
    ⟨M.heightPeriodic t φ,M.spatialRadialPeriodic t φ,M.spatialAngularPeriodic t φ,M.temporalRadialPeriodic t φ,M.temporalAngularPeriodic t φ⟩
  refine ⟨?_,?_,?_⟩
  · intro t φ
    obtain ⟨H0,P0,Q0,R0,A0⟩:=E t φ
    unfold compactChartGraph regularSpatialMomentumR spatialConjugateMomentumR
    simp only [H0,P0,Q0,R0,A0]
  · intro t φ
    obtain ⟨H0,P0,Q0,R0,A0⟩:=E t φ
    unfold compactChartGraph regularSpatialMomentumA spatialConjugateMomentumA
    simp only [H0,P0,Q0,R0,A0]
  · intro t φ
    obtain ⟨H0,P0,Q0,R0,A0⟩:=E t φ
    unfold compactChartGraph regularSpatialHeightForce explicitSpatialHeightForce
    simp only [H0,P0,Q0,R0,A0]

theorem regular_covariant_explicit_height_force_nonnegative {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (H P Q R A : ℝ×ℝ→ℝ) (φ : ℝ):
    0≤regularSpatialHeightForce H P Q R A (t,φ) := by
  unfold regularSpatialHeightForce explicitSpatialHeightForce
  exact div_nonneg (div_nonneg (mul_nonneg (temporal_redshift_positive _).le (temporal_quadratic_nonneg T _ _ _ _))
    (sqrt_nonneg _)) (sq_nonneg _)

#print axioms regular_covariant_spatial_currents_contDiffAt
#print axioms regular_covariant_spatial_currents_periodic
end AdS4CFT3.DiskQES.Covariant
