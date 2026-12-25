import AdS4CFT3.HydroElectricRNFiniteKPolarEFSecondReadoutAuxEval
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

lemma Lp_eval (J:EFSecondReadoutJets) (u:ℝ) (H0:J.A.H u≠0)
    (K0:J.A.K≠0) (q0:J.A.q≠0):
    J.Lp.val u=vvPhiCoef (J.A.b u) J.A.k∧
    J.Lp.vel u=vvPhiCoefD (J.A.b u)∧
    J.Lp.acc u=vvPhiCoefDD (J.A.b u):=by
  have a0:J.A.a≠0:=fun e=>K0 (by simp [EFReadoutInput.K,e])
  obtain ⟨R0,R1,R2⟩:=R_eval J u q0
  unfold Lp vvPhiCoef vvPhiCoefD vvPhiCoefDD quotientHDD quotientH2DD fR fRD fRDD
  refine ⟨?_,?_,?_⟩ <;> simp [c,x,fJ,HJ,HdJ,R0,R1,R2,EFReadoutInput.b,EFReadoutInput.s,efFrequency,EFReadoutInput.K,Background.K]
  all_goals (try simp) <;> field_simp [H0,a0,q0,K0] <;>ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.EFSecondReadoutJets
