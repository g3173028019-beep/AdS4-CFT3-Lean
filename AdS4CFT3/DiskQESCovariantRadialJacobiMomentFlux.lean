import AdS4CFT3.DiskQESCovariantRadialJacobiModeSourceWork

/-! # Explicit coupled radial Jacobi moment flux and forcing

For an arbitrary actual weak state response, each projected
radial-mode equation has precisely two physical derivative
fluxes and two lower-order forces. The factors sqrt(radial
weight), sqrt(angular weight) and integer frequency are
exactly the literal test-gradient scalings. The angular
forces retain the actual time-space mixed minor; the
spatial height force retains redshift variation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def scaledJacobiSpatialModeFlux (t h p a:ℝ) (x:ScaledNormalJet):ℝ :=
  sqrt (radialWeight t)*radialScaledHessianPair t h p a x (scaledNormalBasis 1)

def scaledJacobiTemporalModeFlux (t h p a:ℝ) (x:ScaledNormalJet):ℝ :=
  sqrt (radialWeight t)*radialScaledHessianPair t h p a x (scaledNormalBasis 3)

def scaledJacobiSpatialModeForce (t h p a:ℝ) (q:ℕ) (x y:ScaledNormalJet):ℝ :=
  radialScaledHessianPair t h p a x (scaledNormalBasis 0)-
    (q:ℝ)*sqrt (angularWeight t)*radialScaledHessianPair t h p a y (scaledNormalBasis 2)

def scaledJacobiTemporalModeForce (t h p a:ℝ) (q:ℕ) (y:ScaledNormalJet):ℝ :=
  -(q:ℝ)*sqrt (angularWeight t)*radialScaledHessianPair t h p a y (scaledNormalBasis 4)

theorem scaled_jacobi_mode_flux_density (t h p a:ℝ) (q:ℕ) (x y:ScaledNormalJet) (g k:ℝ→ℝ):
    radialScaledHessianPair t h p a x (actualModeRadialJet g k t)+
      radialScaledHessianPair t h p a y (actualModeAngularJet q g k t)=
      scaledJacobiSpatialModeFlux t h p a x*deriv g t+
      scaledJacobiTemporalModeFlux t h p a x*deriv k t+
      scaledJacobiSpatialModeForce t h p a q x y*g t+
      scaledJacobiTemporalModeForce t h p a q y*k t:=by
  unfold scaledJacobiSpatialModeFlux scaledJacobiTemporalModeFlux scaledJacobiSpatialModeForce scaledJacobiTemporalModeForce
    radialScaledHessianPair radialScaledSecondPair radialScaledFirst actualModeRadialJet actualModeAngularJet
    modeRadialNormalJet modeAngularNormalJet scaledNormalBasis
  norm_num
  ring

def SmallActualCovariantRadialSolution.jacobiSpatialModeFlux {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β t:ℝ):ℝ :=
  scaledJacobiSpatialModeFlux t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
    (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiCosMoments u q β t)

def SmallActualCovariantRadialSolution.jacobiTemporalModeFlux {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β t:ℝ):ℝ :=
  scaledJacobiTemporalModeFlux t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
    (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiCosMoments u q β t)

def SmallActualCovariantRadialSolution.jacobiSpatialModeForce {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β t:ℝ):ℝ :=
  scaledJacobiSpatialModeForce t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
    (radialClosedHeightExtension S.timeSlope t) q (S.weakJacobiCosMoments u q β t) (S.weakJacobiSinMoments u q β t)

def SmallActualCovariantRadialSolution.jacobiTemporalModeForce {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β t:ℝ):ℝ :=
  scaledJacobiTemporalModeForce t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
    (radialClosedHeightExtension S.timeSlope t) q (S.weakJacobiSinMoments u q β t)

theorem SmallActualCovariantRadialSolution.jacobi_mode_flux_density {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β t:ℝ) (g k:ℝ→ℝ):
    radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
      (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiCosMoments u q β t) (actualModeRadialJet g k t)+
    radialScaledHessianPair t (S.height t) (radialClosedHeightExtension S.spaceSlope t)
      (radialClosedHeightExtension S.timeSlope t) (S.weakJacobiSinMoments u q β t) (actualModeAngularJet q g k t)=
      S.jacobiSpatialModeFlux u q β t*deriv g t+S.jacobiTemporalModeFlux u q β t*deriv k t+
      S.jacobiSpatialModeForce u q β t*g t+S.jacobiTemporalModeForce u q β t*k t:=
  scaled_jacobi_mode_flux_density t _ _ _ q _ _ g k

theorem SmallActualCovariantRadialSolution.weak_jacobi_mode_flux_equation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0)
    {g k:ℝ→ℝ} (G:ContDiff ℝ 2 g) (K:ContDiff ℝ 2 k) {a b:ℝ} (A:0<a) (B:b<1)
    (Zg:∀t∉Icc a b,g t=0) (Zk:∀t∉Icc a b,k t=0) (q:ℕ) (β:ℝ):
    (∫t in Ioo (0:ℝ) 1,S.jacobiSpatialModeFlux u q β t*deriv g t+
        S.jacobiTemporalModeFlux u q β t*deriv k t+
        S.jacobiSpatialModeForce u q β t*g t+S.jacobiTemporalModeForce u q β t*k t)+
      (∫t in Ioo (0:ℝ) 1,g t*weakPointwiseCosMoment F q β t)+
      (∫t in Ioo (0:ℝ) 1,k t*weakPointwiseCosMoment J q β t)=0:=by
  have R:=S.actual_weak_jacobi_mode_equation u F J E G K A B Zg Zk q β
  simp_rw [S.jacobi_mode_flux_density] at R
  exact R

theorem SmallActualCovariantRadialSolution.weak_jacobi_spatial_mode_equation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0)
    {g:ℝ→ℝ} (G:ContDiff ℝ 2 g) {a b:ℝ} (A:0<a) (B:b<1)
    (Zg:∀t∉Icc a b,g t=0) (q:ℕ) (β:ℝ):
    (∫t in Ioo (0:ℝ) 1,S.jacobiSpatialModeFlux u q β t*deriv g t+S.jacobiSpatialModeForce u q β t*g t)+
      ∫t in Ioo (0:ℝ) 1,g t*weakPointwiseCosMoment F q β t=0:=by
  have R:=S.weak_jacobi_mode_flux_equation u F J E G (contDiff_const (c:=(0:ℝ))) A B Zg
    (fun _ _=>rfl) q β
  simpa only [deriv_const,mul_zero,zero_mul,add_zero,integral_zero] using R

theorem SmallActualCovariantRadialSolution.weak_jacobi_temporal_mode_equation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (F J:DiskGradientL2)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F J v=0)
    {k:ℝ→ℝ} (K:ContDiff ℝ 2 k) {a b:ℝ} (A:0<a) (B:b<1)
    (Zk:∀t∉Icc a b,k t=0) (q:ℕ) (β:ℝ):
    (∫t in Ioo (0:ℝ) 1,S.jacobiTemporalModeFlux u q β t*deriv k t+S.jacobiTemporalModeForce u q β t*k t)+
      ∫t in Ioo (0:ℝ) 1,k t*weakPointwiseCosMoment J q β t=0:=by
  have R:=S.weak_jacobi_mode_flux_equation u F J E (contDiff_const (c:=(0:ℝ))) K A B
    (fun _ _=>rfl) Zk q β
  simpa only [deriv_const,mul_zero,zero_mul,add_zero,zero_add,integral_zero] using R

#print axioms SmallActualCovariantRadialSolution.weak_jacobi_spatial_mode_equation
#print axioms SmallActualCovariantRadialSolution.weak_jacobi_temporal_mode_equation
end AdS4CFT3.DiskQES.Covariant
