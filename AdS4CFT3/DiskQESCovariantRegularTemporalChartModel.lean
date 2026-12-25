import AdS4CFT3.DiskQESCovariantTemporalCompactPhysicalTest
import AdS4CFT3.DiskQESAngularRegularStrongEulerGreen

/-! # Explicit regular covariant temporal momentum model

Keep the actual measured spatial graph and actual complete
temporal gradient. If their measured height and derivative
representatives have C³ periodic chart extensions and an
everywhere strictly spacelike interior determinant, the two
literal temporal loss momenta are C³ on the open chart.
They agree a.e. with the true weak momenta. On any compact
interior radial collar the genuine positive gap has a positive
minimum. These are stated solution-specific regularity
hypotheses, not inferred from a.e. spacelikeness alone.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

def regularTemporalDeterminant (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  determinant x.1 (H x) (P x) (Q x) (R x) (A x)

def regularTemporalMomentumR (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  redshift (H x)*temporalMatrixRadial x.1 (P x) (Q x) (R x) (A x)/
    (x.1^2*sqrt (regularTemporalDeterminant H P Q R A x))

def regularTemporalMomentumA (H P Q R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  redshift (H x)*temporalMatrixAngular x.1 (P x) (Q x) (R x) (A x)/
    (x.1^2*sqrt (regularTemporalDeterminant H P Q R A x))

structure RegularTemporalChartModel (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert)
    (H P Q R A : ℝ×ℝ→ℝ) : Prop where
  heightSmooth : ContDiff ℝ 3 H
  spatialRadialSmooth : ContDiff ℝ 3 P
  spatialAngularSmooth : ContDiff ℝ 3 Q
  temporalRadialSmooth : ContDiff ℝ 3 R
  temporalAngularSmooth : ContDiff ℝ 3 A
  heightPeriodic : CirclePeriodicGraph (compactChartGraph H)
  spatialRadialPeriodic : CirclePeriodicGraph (compactChartGraph P)
  spatialAngularPeriodic : CirclePeriodicGraph (compactChartGraph Q)
  temporalRadialPeriodic : CirclePeriodicGraph (compactChartGraph R)
  temporalAngularPeriodic : CirclePeriodicGraph (compactChartGraph A)
  heightRep : measuredGraphHeight h=ᵐ[diskMeasure] H
  spatialRadialRep : measuredGraphR h=ᵐ[diskMeasure] P
  spatialAngularRep : measuredGraphA h=ᵐ[diskMeasure] Q
  temporalRadialRep : weakUnweightedR u=ᵐ[diskMeasure] R
  temporalAngularRep : weakUnweightedA u=ᵐ[diskMeasure] A
  strictInterior : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→0<regularTemporalDeterminant H P Q R A x

theorem regular_temporal_chart_determinant_rep {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ}
    (M : RegularTemporalChartModel h u H P Q R A):
    weakTemporalDeterminant h u=ᵐ[diskMeasure] regularTemporalDeterminant H P Q R A := by
  filter_upwards [M.heightRep,M.spatialRadialRep,M.spatialAngularRep,M.temporalRadialRep,M.temporalAngularRep] with x H0 P0 Q0 R0 A0
  unfold weakTemporalDeterminant regularTemporalDeterminant
  rw [H0,P0,Q0,R0,A0]

theorem regular_temporal_chart_momenta_rep {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ}
    (M : RegularTemporalChartModel h u H P Q R A):
    weakTemporalPhysicalMomentumR h u=ᵐ[diskMeasure] regularTemporalMomentumR H P Q R A ∧
    weakTemporalPhysicalMomentumA h u=ᵐ[diskMeasure] regularTemporalMomentumA H P Q R A := by
  have D:=regular_temporal_chart_determinant_rep M
  constructor
  · filter_upwards [M.heightRep,M.spatialRadialRep,M.spatialAngularRep,M.temporalRadialRep,M.temporalAngularRep,D] with x H0 P0 Q0 R0 A0 D0
    unfold weakTemporalPhysicalMomentumR regularTemporalMomentumR
    rw [H0,P0,Q0,R0,A0,D0]
  · filter_upwards [M.heightRep,M.spatialRadialRep,M.spatialAngularRep,M.temporalRadialRep,M.temporalAngularRep,D] with x H0 P0 Q0 R0 A0 D0
    unfold weakTemporalPhysicalMomentumA regularTemporalMomentumA
    rw [H0,P0,Q0,R0,A0,D0]

theorem regular_temporal_chart_momenta_periodic {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ}
    (M : RegularTemporalChartModel h u H P Q R A):
    CirclePeriodicGraph (compactChartGraph (regularTemporalMomentumR H P Q R A)) ∧
    CirclePeriodicGraph (compactChartGraph (regularTemporalMomentumA H P Q R A)) := by
  have E(t φ : ℝ):
      H (t,φ+2*π)=H (t,φ) ∧ P (t,φ+2*π)=P (t,φ) ∧ Q (t,φ+2*π)=Q (t,φ) ∧
      R (t,φ+2*π)=R (t,φ) ∧ A (t,φ+2*π)=A (t,φ):=
    ⟨M.heightPeriodic t φ,M.spatialRadialPeriodic t φ,M.spatialAngularPeriodic t φ,M.temporalRadialPeriodic t φ,M.temporalAngularPeriodic t φ⟩
  constructor
  · intro t φ
    obtain ⟨H0,P0,Q0,R0,A0⟩:=E t φ
    unfold compactChartGraph regularTemporalMomentumR regularTemporalDeterminant
    simp only [H0,P0,Q0,R0,A0]
  · intro t φ
    obtain ⟨H0,P0,Q0,R0,A0⟩:=E t φ
    unfold compactChartGraph regularTemporalMomentumA regularTemporalDeterminant
    simp only [H0,P0,Q0,R0,A0]

theorem regular_temporal_chart_determinant_contDiffAt {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ}
    (M : RegularTemporalChartModel h u H P Q R A)
    {x : ℝ×ℝ} (T : x.1∈Ioo (0:ℝ) 1):
    ContDiffAt ℝ 3 (regularTemporalDeterminant H P Q R A) x := by
  have V:ContDiffAt ℝ 3 (fun x:ℝ×ℝ=>ang x.1) x:=by unfold ang;fun_prop
  have H0:ContDiffAt ℝ 3 (fun x=>redshift (H x)) x:=by unfold redshift;exact (M.heightSmooth.contDiffAt.neg.exp).pow 2
  have P0:=M.spatialRadialSmooth.contDiffAt (x:=x)
  have Q0:=M.spatialAngularSmooth.contDiffAt (x:=x)
  have R0:=M.temporalRadialSmooth.contDiffAt (x:=x)
  have A0:=M.temporalAngularSmooth.contDiffAt (x:=x)
  have K1:ContDiffAt ℝ 3 (fun x=>K x.1 (P x) (Q x)) x:=by
    unfold K
    exact (V.mul (P0.pow 2)).add ((Q0.pow 2).div V (ang_pos T).ne')
  have K2:ContDiffAt ℝ 3 (fun x=>K x.1 (R x) (A x)) x:=by
    unfold K
    exact (V.mul (R0.pow 2)).add ((A0.pow 2).div V (ang_pos T).ne')
  have B:ContDiffAt ℝ 3 (fun x=>minor (P x) (Q x) (R x) (A x)) x:=
    (P0.mul A0).sub (Q0.mul R0)
  unfold regularTemporalDeterminant determinant
  exact ((contDiffAt_const.add K1).sub (H0.mul K2)).sub (H0.mul (B.pow 2))

set_option maxHeartbeats 500000 in
theorem regular_temporal_chart_momenta_contDiffAt {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ}
    (M : RegularTemporalChartModel h u H P Q R A)
    {x : ℝ×ℝ} (T : x.1∈Ioo (0:ℝ) 1):
    ContDiffAt ℝ 3 (regularTemporalMomentumR H P Q R A) x ∧ ContDiffAt ℝ 3 (regularTemporalMomentumA H P Q R A) x := by
  have D:=regular_temporal_chart_determinant_contDiffAt M T
  have J:ContDiffAt ℝ 3 (fun x:ℝ×ℝ=>x.1^2*sqrt (regularTemporalDeterminant H P Q R A x)) x:=
    (contDiff_fst.contDiffAt.pow 2).mul (D.sqrt (M.strictInterior x T).ne')
  have J0:x.1^2*sqrt (regularTemporalDeterminant H P Q R A x)≠0:=
    (mul_pos (sq_pos_of_pos T.1) (sqrt_pos.mpr (M.strictInterior x T))).ne'
  have H0:ContDiffAt ℝ 3 (fun x=>redshift (H x)) x:=by unfold redshift;exact (M.heightSmooth.contDiffAt.neg.exp).pow 2
  have V:ContDiffAt ℝ 3 (fun x:ℝ×ℝ=>ang x.1) x:=by unfold ang;fun_prop
  have P0:=M.spatialRadialSmooth.contDiffAt (x:=x)
  have Q0:=M.spatialAngularSmooth.contDiffAt (x:=x)
  have R0:=M.temporalRadialSmooth.contDiffAt (x:=x)
  have A0:=M.temporalAngularSmooth.contDiffAt (x:=x)
  have E:ContDiffAt ℝ 3 (fun x=>temporalMatrixRadial x.1 (P x) (Q x) (R x) (A x)) x:=by
    unfold temporalMatrixRadial temporal11 temporal12
    exact ((V.add (Q0.pow 2)).mul R0).add ((P0.neg.mul Q0).mul A0)
  have F:ContDiffAt ℝ 3 (fun x=>temporalMatrixAngular x.1 (P x) (Q x) (R x) (A x)) x:=by
    unfold temporalMatrixAngular temporal22 temporal12
    exact ((P0.neg.mul Q0).mul R0).add (((contDiffAt_const.div V (ang_pos T).ne').add (P0.pow 2)).mul A0)
  exact ⟨(H0.mul E).div J J0,(H0.mul F).div J J0⟩

theorem regular_temporal_chart_collar_gap {h : ℝ→ℝ→ℝ} {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ}
    (M : RegularTemporalChartModel h u H P Q R A) {a b : ℝ} (A0 : 0<a) (B0 : b<1) (AB : a≤b):
    ∃δ>0,∀ᵐx ∂diskMeasure,x.1∈Icc a b→δ≤weakTemporalDeterminant h u x := by
  let S:=Icc a b ×ˢ Icc (0:ℝ) (2*π)
  have S0: S.Nonempty:=⟨(a,0),⟨⟨le_rfl,AB⟩,⟨le_rfl,mul_nonneg (by norm_num) pi_pos.le⟩⟩⟩
  have T:∀x∈S,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A0.trans_le X.1.1,X.1.2.trans_lt B0⟩
  have C:ContinuousOn (regularTemporalDeterminant H P Q R A) S:=fun x X=>
    (regular_temporal_chart_determinant_contDiffAt M (T x X)).continuousAt.continuousWithinAt
  obtain ⟨x,X,L⟩:=(isCompact_Icc.prod isCompact_Icc : IsCompact S).exists_isMinOn S0 C
  refine ⟨regularTemporalDeterminant H P Q R A x,M.strictInterior x (T x X),?_⟩
  filter_upwards [regular_temporal_chart_determinant_rep M,ae_actual_angular_chart] with y Y Z I
  rw [Y]
  exact L ⟨I,Ioc_subset_Icc_self Z⟩

#print axioms regular_temporal_chart_momenta_contDiffAt
#print axioms regular_temporal_chart_collar_gap
end AdS4CFT3.DiskQES.Covariant
