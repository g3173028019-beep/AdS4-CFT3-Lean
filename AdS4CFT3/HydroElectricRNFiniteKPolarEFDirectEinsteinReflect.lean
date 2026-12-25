import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalSymmetry
/-!
# Symmetry and parity of the direct EF Einstein tensor

The metric readout is polar: all perturbations odd under
y→−y vanish. This holds at the level of the directly contracted
covariant residual. The reflected entries of the symmetric
rank-two Einstein tensor agree, so the seven nonzero candidates
suffice to close every coordinate component.
-/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFCovariant

theorem efEinstein_reflect_nonzero (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    let r:=efEinsteinResidual b s k e d dd
    r 1 0=r 0 1∧r 2 0=r 0 2∧r 2 1=r 1 2:=by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals
    apply sub_eq_zero.mp
    unfold efEinsteinResidual EinsteinVar
    rw [show ∀i j:Fin 4,
      RicVar (efPhysicalMetricJet b) (efPhysicalVariationJet b.x s k e d dd) i j +
        3*(efPhysicalVariationJet b.x s k e d dd).h i j -
        2/b.a*stressVar (efPhysicalMetricJet b) (efPhysicalVariationJet b.x s k e d dd)
          (efFieldBackground b.a) (efFieldPert s k e d) i j -
        (RicVar (efPhysicalMetricJet b) (efPhysicalVariationJet b.x s k e d dd) j i +
        3*(efPhysicalVariationJet b.x s k e d dd).h j i -
        2/b.a*stressVar (efPhysicalMetricJet b) (efPhysicalVariationJet b.x s k e d dd)
          (efFieldBackground b.a) (efFieldPert s k e d) j i)=
      (RicVar (efPhysicalMetricJet b) (efPhysicalVariationJet b.x s k e d dd) i j -
      RicVar (efPhysicalMetricJet b) (efPhysicalVariationJet b.x s k e d dd) j i)+
      3*((efPhysicalVariationJet b.x s k e d dd).h i j-(efPhysicalVariationJet b.x s k e d dd).h j i)-
      2/b.a*(stressVar (efPhysicalMetricJet b) (efPhysicalVariationJet b.x s k e d dd)
          (efFieldBackground b.a) (efFieldPert s k e d) i j-
        stressVar (efPhysicalMetricJet b) (efPhysicalVariationJet b.x s k e d dd)
          (efFieldBackground b.a) (efFieldPert s k e d) j i) by intro i j;ring]
    rw [ef_ricci_antisymmetric_trace]
    simp [gammaVarD,inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
      efPhysicalMetricJet,efPhysicalVariationJet,efUnscaledH,efUnscaledHD,
      efUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,efMetricPert,
      invariantMetricMatrix,efFieldBackground,efFieldPert,efGaugePartialJet,
      invariantMaxwellVector,efWave,mm,EFCovariant.trans,trace,Fin.sum_univ_four]
    field_simp [a0,x0]
    ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
