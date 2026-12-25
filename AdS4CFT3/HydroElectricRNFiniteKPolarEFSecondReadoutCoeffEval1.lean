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

lemma Ld_eval (J:EFSecondReadoutJets) (u:ℝ) (H0:J.A.H u≠0)
    (K0:J.A.K≠0) (q0:J.A.q≠0):
    J.Ld.val u=vvPhiDCoef (J.A.b u) J.A.k∧
    J.Ld.vel u=vvPhiDCoefD (J.A.b u) J.A.k∧
    J.Ld.acc u=vvPhiDCoefDD (J.A.b u):=by
  have a0:J.A.a≠0:=fun e=>K0 (by simp [EFReadoutInput.K,e])
  obtain ⟨R0,R1,R2⟩:=R_eval J u q0
  unfold Ld vvPhiDCoef vvPhiDCoefD vvPhiDCoefDD quotientHDD fR fRD fRDD
  refine ⟨?_,?_,?_⟩ <;> simp [c,x,fJ,HJ,R0,R1,R2,EFReadoutInput.b,EFReadoutInput.s,efFrequency,EFReadoutInput.K,Background.K]
  all_goals (try simp) <;> field_simp [H0,a0,q0,K0] <;>ring

lemma Lv_eval (J:EFSecondReadoutJets) (u:ℝ) (H0:J.A.H u≠0) (q0:J.A.q≠0):
    J.Lv.val u=vvVCoef (J.A.b u)∧J.Lv.vel u=vvVCoefD (J.A.b u)∧
      J.Lv.acc u=vvVCoefDD (J.A.b u):=by
  obtain ⟨R0,R1,R2⟩:=R_eval J u q0
  unfold Lv vvVCoef vvVCoefD vvVCoefDD quotientHDD quotientH2DD fR fRD fRDD
  refine ⟨?_,?_,?_⟩ <;> simp [c,x,fJ,HJ,R0,R1,R2,EFReadoutInput.b]
  all_goals field_simp [H0,q0] <;>ring

lemma Lvd_eval (J:EFSecondReadoutJets) (u:ℝ) (H0:J.A.H u≠0) (K0:J.A.K≠0):
    J.Lvd.val u=vvVDCoef (J.A.b u)∧J.Lvd.vel u=vvVDCoefD (J.A.b u)∧
      J.Lvd.acc u=vvVDCoefDD (J.A.b u):=by
  have a0:J.A.a≠0:=fun e=>K0 (by simp [EFReadoutInput.K,e])
  have q0:J.A.q≠0:=fun e=>K0 (by simp [EFReadoutInput.K,e])
  unfold Lvd vvVDCoef vvVDCoefD vvVDCoefDD quotientHDD
  refine ⟨?_,?_,?_⟩ <;> simp [c,x,fJ,HJ,EFReadoutInput.b,EFReadoutInput.K,Background.K]
  all_goals field_simp [H0,K0,a0,q0] <;>ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.EFSecondReadoutJets
