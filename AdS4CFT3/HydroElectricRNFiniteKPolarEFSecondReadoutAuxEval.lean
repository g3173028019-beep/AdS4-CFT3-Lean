import AdS4CFT3.HydroElectricRNFiniteKPolarEFSecondReadoutJets
/-!
# Explicit evaluation of the true temporal EF second-order jets

The independently derived coefficient and field formulas used
by the direct Einstein residuals are the first and second
derivatives of the actual regular EF jet readout.
-/
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.EFSecondReadoutJets

lemma R_eval (J:EFSecondReadoutJets) (u:ℝ) (q0:J.A.q≠0):
    J.R.val u=radialFactor (J.A.b u)∧J.R.vel u=factorD (J.A.b u)∧
      J.R.acc u=factorDD (J.A.b u):=by
  unfold R c x
  refine ⟨?_,?_,?_⟩ <;> simp [radialFactor,factorD,factorDD,EFReadoutInput.b,div_eq_mul_inv,q0]
  all_goals ring

lemma T_eval (J:EFSecondReadoutJets) (u:ℝ) (H0:J.A.H u≠0):
    J.T.val u=phiAux (J.A.b u) (J.A.j u)∧
    J.T.vel u=phiAuxD (J.A.b u) (J.A.j u)∧
    J.T.acc u=phiAuxDD (J.A.b u) (J.A.j u) (J.φddd u) (J.vdd u):=by
  unfold T phiAux phiAuxD phiAuxDD
  refine ⟨?_,?_,?_⟩ <;> simp [c,HdJ,HJ,phiJ,vJ,phidJ,EFReadoutInput.b,EFReadoutInput.j,div_eq_mul_inv]
  all_goals field_simp [H0] <;>ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.EFSecondReadoutJets
