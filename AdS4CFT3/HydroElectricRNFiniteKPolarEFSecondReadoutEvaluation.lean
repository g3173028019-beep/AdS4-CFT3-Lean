import AdS4CFT3.HydroElectricRNFiniteKPolarEFSecondReadoutCoeffEval1
import AdS4CFT3.HydroElectricRNFiniteKPolarEFSecondReadoutCoeffEval2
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

lemma L_eval (J:EFSecondReadoutJets) (u:ℝ) (H0:J.A.H u≠0)
    (K0:J.A.K≠0) (q0:J.A.q≠0):
    J.L.val u=efVVPart (J.A.b u) J.A.k (J.A.j u)∧
    J.L.vel u=efVVPartD (J.A.b u) J.A.k (J.A.j u) (J.vdd u)∧
    J.L.acc u=efVVPartDD (J.A.b u) J.A.k (J.A.j u) (J.φddd u) (J.vdd u) (J.vddd u):=by
  obtain ⟨d0,d1,d2⟩:=Ld_eval J u H0 K0 q0
  obtain ⟨p0,p1,p2⟩:=Lp_eval J u H0 K0 q0
  obtain ⟨v0,v1,v2⟩:=Lv_eval J u H0 q0
  obtain ⟨w0,w1,w2⟩:=Lvd_eval J u H0 K0
  rw [vvPart_split]
  unfold L efVVPartD efVVPartDD
  refine ⟨?_,?_,?_⟩ <;> simp [d0,d1,d2,p0,p1,p2,v0,v1,v2,w0,w1,w2,phiJ,phidJ,vJ,vdJ,EFReadoutInput.j]
  all_goals ring_nf <;> simp

lemma VV_eval (J:EFSecondReadoutJets) (u:ℝ) (H0:J.A.H u≠0)
    (K0:J.A.K≠0) (q0:J.A.q≠0):
    J.VV.val u=efVV (J.A.b u) J.A.k (J.A.j u)∧
    J.VV.vel u=efVVD (J.A.b u) J.A.k (J.A.j u) (J.vdd u)∧
    J.VV.acc u=efVVDD (J.A.b u) J.A.k (J.A.j u) (J.φddd u) (J.vdd u) (J.vddd u):=by
  obtain ⟨L0,L1,L2⟩:=L_eval J u H0 K0 q0
  unfold VV efVV efVVD efVVDD
  refine ⟨?_,?_,?_⟩ <;> simp [c,x,L0,L1,L2,fJ,fpJ,phiJ,EFReadoutInput.j,EFReadoutInput.b,
    EFReadoutInput.s,efFrequency]
  all_goals ring_nf <;> simp

lemma VZ_eval (J:EFSecondReadoutJets) (u:ℝ) (H0:J.A.H u≠0) (K0:J.A.K≠0):
    J.VZ.val u=efVZ (J.A.b u) J.A.k (J.A.j u)∧
    J.VZ.vel u=efVZD (J.A.b u) J.A.k (J.A.j u)∧
    J.VZ.acc u=efVZDD (J.A.b u) J.A.k (J.A.j u) (J.φddd u) (J.vdd u):=by
  obtain ⟨T0,T1,T2⟩:=T_eval J u H0
  unfold VZ efVZ efVZD efVZDD
  refine ⟨?_,?_,?_⟩ <;> simp [c,x,T0,T1,T2,phiJ,fJ,phiAux,EFReadoutInput.j,EFReadoutInput.b,EFReadoutInput.K,Background.K]
  all_goals ring_nf <;> simp

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.EFSecondReadoutJets
