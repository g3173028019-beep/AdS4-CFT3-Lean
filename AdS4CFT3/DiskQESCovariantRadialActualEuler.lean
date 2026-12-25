import AdS4CFT3.DiskQESCovariantRadialHamiltonian
import AdS4CFT3.DiskQESCovariantCoupledCircularFlux

/-! # Actual radial Hamilton equations with physical tail conditions

A rotationally invariant regular two-normal saddle has identically
zero angular momenta. Its actual radial currents obey the Hamilton
system and the two real axis-tail conditions, not merely a pointwise
spacelike algebraic inversion. The temporal source has the sign of
the positive time-loss momentum; its backreaction is the positive
height derivative a J_t of the Lorentzian density. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def radialChart (f : ℝ→ℝ) (x : ℝ×ℝ):ℝ:=f x.1

theorem radial_chart_momenta (h p a : ℝ→ℝ) (x : ℝ×ℝ):
    regularSpatialMomentumR (radialChart h) (radialChart p) 0 (radialChart a) 0 x=
      radialCovariantSpatialCurrent x.1 (h x.1) (p x.1) (a x.1) ∧
    regularTemporalMomentumR (radialChart h) (radialChart p) 0 (radialChart a) 0 x=
      radialCovariantTemporalCurrent x.1 (h x.1) (p x.1) (a x.1) ∧
    regularSpatialMomentumA (radialChart h) (radialChart p) 0 (radialChart a) 0 x=0 ∧
    regularTemporalMomentumA (radialChart h) (radialChart p) 0 (radialChart a) 0 x=0 ∧
    regularSpatialHeightForce (radialChart h) (radialChart p) 0 (radialChart a) 0 x=
      a x.1*radialCovariantTemporalCurrent x.1 (h x.1) (p x.1) (a x.1) := by
  simp only [regularSpatialMomentumR,regularTemporalMomentumR,regularSpatialMomentumA,
    regularTemporalMomentumA,regularSpatialHeightForce,spatialConjugateMomentumR,spatialConjugateMomentumA,
    explicitSpatialHeightForce,regularTemporalDeterminant,temporalMatrixRadial,temporalMatrixAngular,
    temporal11,temporal12,temporal22,temporalQuadratic,radialChart,Pi.zero_apply,minor,K,
    mul_zero,zero_mul,sub_zero,zero_sub,zero_div,add_zero,zero_pow (by decide : (2:ℕ)≠0),
    neg_zero,radialCovariantSpatialCurrent,radialCovariantTemporalCurrent,radialCovariantDet]
  constructor
  · simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  constructor
  · ring
  refine ⟨True.intro,True.intro,?_⟩
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem radial_chart_mean (f : ℝ→ℝ) (t : ℝ):
    prescribedCircularMean (radialChart f) t=f t := by
  unfold prescribedCircularMean radialChart
  change (∫φ:ℝ in (0:ℝ)..2*π,f t)/(2*π)=f t
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [two_pi_pos.ne']

theorem actual_radial_covariant_tail_laws {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    (H P A Fs Ft : ℝ→ℝ)
    (M : RegularTemporalChartModel h u.1 (radialChart H) (radialChart P) 0 (radialChart A) 0)
    (CS : ContDiff ℝ 2 (radialChart Fs)) (CT : ContDiff ℝ 2 (radialChart Ft))
    (epsS epsT : ℝ) (LS : ActualCovariantLocalSpatialMinimum h u.1 (radialChart Fs) epsS)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT w)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialCovariantSpatialCurrent t (H t) (P t) (A t)=
      -(∫s in t..1,A s*radialCovariantTemporalCurrent s (H s) (P s) (A s)+epsS*Fs s) ∧
    radialCovariantTemporalCurrent t (H t) (P t) (A t)=
      ∫s in t..1,epsT*Ft s := by
  have PS:CirclePeriodicGraph (compactChartGraph (radialChart Fs)):=fun _ _=>rfl
  have PT:CirclePeriodicGraph (compactChartGraph (radialChart Ft)):=fun _ _=>rfl
  have E:=actual_regular_covariant_coupled_circular_flux_laws S P0 u U M CS CT PS PT epsS epsT LS LT T
  have E1:regularSpatialMomentumR (radialChart H) (radialChart P) 0 (radialChart A) 0=
      radialChart (fun s=>radialCovariantSpatialCurrent s (H s) (P s) (A s)):=by
    funext x;exact (radial_chart_momenta H P A x).1
  have E2:regularTemporalMomentumR (radialChart H) (radialChart P) 0 (radialChart A) 0=
      radialChart (fun s=>radialCovariantTemporalCurrent s (H s) (P s) (A s)):=by
    funext x;exact (radial_chart_momenta H P A x).2.1
  have E3:covariantSpatialEulerSource (radialChart H) (radialChart P) 0 (radialChart A) 0 (radialChart Fs) epsS=
      radialChart (fun s=>A s*radialCovariantTemporalCurrent s (H s) (P s) (A s)+epsS*Fs s):=by
    funext x
    unfold covariantSpatialEulerSource
    change regularSpatialHeightForce _ _ _ _ _ x+epsS*Fs x.1 =
      A x.1*radialCovariantTemporalCurrent x.1 (H x.1) (P x.1) (A x.1)+epsS*Fs x.1
    rw [(radial_chart_momenta H P A x).2.2.2.2]
  have E4:covariantTemporalLossEulerSource (radialChart Ft) epsT=
      radialChart (fun s=> -(epsT*Ft s)):=by
    funext x;unfold covariantTemporalLossEulerSource radialChart;ring
  rw [E1,E2,E3,E4] at E
  simp only [radial_chart_mean,intervalIntegral.integral_neg,neg_neg] at E
  exact E

theorem actual_radial_covariant_hamilton_system {h : ℝ→ℝ→ℝ} {B lo hi : ℝ}
    (S : FixedSpatialTemporalBounds h B lo hi) (P0 : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure S.shape P0) (U : u∈periodicTemporalDomain S.shape P0)
    (H P A Fs Ft : ℝ→ℝ)
    (M : RegularTemporalChartModel h u.1 (radialChart H) (radialChart P) 0 (radialChart A) 0)
    (CS : ContDiff ℝ 2 (radialChart Fs)) (CT : ContDiff ℝ 2 (radialChart Ft))
    (epsS epsT : ℝ) (LS : ActualCovariantLocalSpatialMinimum h u.1 (radialChart Fs) epsS)
    (LT : ∀w∈periodicTemporalDomain S.shape P0,
      actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT u≤
        actualWeakTemporalNegativeScore S.shape P0 (actualPrescribedContinuousStateForce CT.continuous) epsT w)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    let j:=fun s=>radialCovariantSpatialCurrent s (H s) (P s) (A s)
    let k:=fun s=>radialCovariantTemporalCurrent s (H s) (P s) (A s)
    0<radialCovariantInverseGap t (H t) (j t) (k t) ∧
    P t=radialCovariantInverseSpatial t (H t) (j t) (k t) ∧
    A t=radialCovariantInverseTemporal t (H t) (j t) (k t) ∧
    deriv j t=A t*k t+epsS*Fs t ∧ deriv k t= -epsT*Ft t := by
  dsimp only
  have PS:CirclePeriodicGraph (compactChartGraph (radialChart Fs)):=fun _ _=>rfl
  have PT:CirclePeriodicGraph (compactChartGraph (radialChart Ft)):=fun _ _=>rfl
  have V:π∈Ioo (0:ℝ) (2*π):=⟨pi_pos,by linarith only [pi_pos]⟩
  have E:=actual_regular_covariant_coupled_normal_euler S P0 u U M CS CT PS PT epsS epsT LS LT T V
  have E1:(fun s=>regularSpatialMomentumR (radialChart H) (radialChart P) 0 (radialChart A) 0 (s,π))=
    fun s=>radialCovariantSpatialCurrent s (H s) (P s) (A s):=by funext s;exact (radial_chart_momenta H P A (s,π)).1
  have E2:(fun s=>regularTemporalMomentumR (radialChart H) (radialChart P) 0 (radialChart A) 0 (s,π))=
    fun s=>radialCovariantTemporalCurrent s (H s) (P s) (A s):=by funext s;exact (radial_chart_momenta H P A (s,π)).2.1
  have E3:(fun φ=>regularSpatialMomentumA (radialChart H) (radialChart P) 0 (radialChart A) 0 (t,φ))=
    fun _:ℝ=>0:=by funext φ;exact (radial_chart_momenta H P A (t,φ)).2.2.1
  have E4:(fun φ=>regularTemporalMomentumA (radialChart H) (radialChart P) 0 (radialChart A) 0 (t,φ))=
    fun _:ℝ=>0:=by funext φ;exact (radial_chart_momenta H P A (t,φ)).2.2.2.1
  rw [E1,E2,E3,E4,(radial_chart_momenta H P A (t,π)).2.2.2.2] at E
  simp only [deriv_const,add_zero,radialChart] at E
  have D:0<radialCovariantDet t (H t) (P t) (A t):=M.strictInterior (t,π) T
  obtain ⟨W,Z⟩:=radial_covariant_inverse_slopes_exact T (H t) (P t) (A t) D
  exact ⟨radial_covariant_inverse_gap_pos_of_slopes T _ _ _ D,W.symm,Z.symm,E⟩

#print axioms actual_radial_covariant_tail_laws
#print axioms actual_radial_covariant_hamilton_system
end AdS4CFT3.DiskQES.Covariant
