import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricCoefficientDeriv
/-!
# True radial metric slopes of all EF readout components

The first derivative of the null-radial constraint fields
is not an independent jet. It comes from the actual regular
invariant trajectories, exact RN background derivatives and
ordinary product/quotient differentiation.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

lemma phiAux_deriv {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>phiAux (A.b x) (A.j x)) (phiAuxD (A.b u) (A.j u)) u:=by
  have P:HasDerivAt (fun x=>(A.b x).Hd/A.H x*A.φ x)
      (((A.b u).Hdd*A.H u-(A.b u).Hd*(A.b u).Hd)/A.H u^2*A.φ u+
        (A.b u).Hd/A.H u*A.φd u) u:=(J.HdD.fun_div J.HD J.H0).fun_mul J.phiD
  have V:HasDerivAt (fun x=>4*A.v x/A.H x)
      ((4*A.vd u*A.H u-4*A.v u*(A.b u).Hd)/A.H u^2) u:=
    (J.vD.const_mul (4:ℂ)).fun_div J.HD J.H0
  apply ((P.fun_add V).fun_add J.phidD).congr_deriv
  unfold phiAuxD EFReadoutInput.j
  dsimp only [EFReadoutInput.b]
  field_simp [J.H0]
  ring

lemma efUU_deriv {A:EFReadoutInput} {u:ℝ} {φddd vdd:ℂ} (J:EFMetricPointJets A u φddd vdd):
    HasDerivAt (fun x=>(A.output x).uu) (efUUD (A.b u) (A.j u) φddd vdd) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have K0:A.K≠0:=mul_ne_zero J.a0 (pow_ne_zero 2 J.q0)
  have P:=((x.const_mul 2).div_const A.K).fun_mul J.phiddD
  have Q:=(((factor_derivative A u).const_mul (-4:ℂ)).fun_div J.HD J.H0).const_add (4/A.K)
  have QD:=Q.fun_mul J.phidD
  have V:=(((x.const_mul (16:ℂ)).fun_div (J.HD.mul_const (A.q^2))
    (mul_ne_zero J.H0 (pow_ne_zero 2 J.q0)))).fun_mul J.phiD
  have VD:=(((x.const_mul (16:ℂ)).fun_div (J.HD.mul_const A.K)
    (mul_ne_zero J.H0 K0))).fun_mul J.vdD
  have D:=((P.fun_add QD).fun_sub V).fun_add VD
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · unfold efUUD
    dsimp only [EFReadoutInput.b,EFReadoutInput.j,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
    field_simp [J.H0,J.a0,J.q0]
    ring
  · filter_upwards [] with y
    unfold EFReadoutInput.output efReadout efUU
    dsimp only [EFReadoutInput.b,EFReadoutInput.j,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
    ring

lemma efVU_deriv {A:EFReadoutInput} {u:ℝ} {φddd vdd:ℂ} (J:EFMetricPointJets A u φddd vdd):
    HasDerivAt (fun x=>(A.output x).vu) (efVUD (A.b u) A.k (A.j u) φddd vdd) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have P:=(vvPart_derivative J.toEFMaxwellPointJets).div_const 2
  have Q:=(J.fD.fun_mul (efUU_deriv J)).div_const 2
  have V:=((x.pow 2).div_const 2).fun_mul (phiAux_deriv J.toEFMaxwellPointJets)
  have D:=(P.fun_add Q).fun_sub V
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · unfold efVUD
    simp only [Pi.pow_apply,Pi.neg_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    dsimp only [EFReadoutInput.b,EFReadoutInput.j,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency,EFReadoutInput.output,efReadout]
    ring
  · filter_upwards [] with y
    unfold EFReadoutInput.output efReadout efVU phiAux
    dsimp only [EFReadoutInput.b,EFReadoutInput.j,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
    rfl

lemma efVV_deriv {A:EFReadoutInput} {u:ℝ} {φddd vdd:ℂ} (J:EFMetricPointJets A u φddd vdd):
    HasDerivAt (fun x=>(A.output x).vv) (efVVD (A.b u) A.k (A.j u) vdd) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have P:=(((x.pow 2).neg.fun_mul ((J.fpD.div_const 2).add_const A.s))).fun_mul J.phiD
  have Q:=J.fD.fun_mul (vvPart_derivative J.toEFMaxwellPointJets)
  have D:=P.fun_add Q
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · unfold efVVD
    simp only [Pi.pow_apply,Pi.neg_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    dsimp only [EFReadoutInput.b,EFReadoutInput.j,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency,EFReadoutInput.output,efReadout]
    ring
  · filter_upwards [] with y
    unfold EFReadoutInput.output efReadout efVV
    simp only [Pi.pow_apply,Pi.neg_apply]
    dsimp only [EFReadoutInput.b,EFReadoutInput.j,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency,EFReadoutInput.output,efReadout]

lemma efVZ_deriv {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>(A.output x).vz) (efVZD (A.b u) A.k (A.j u)) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have P:=((J.fD.mul_const A.k).fun_mul x).div_const A.K
  have Q:=P.fun_mul (phiAux_deriv J)
  have R:=(((x.const_mul A.w).div_const A.q).fun_add (((x.pow 2).const_mul A.k).div_const 2)).fun_mul J.phiD
  have D:=Q.fun_sub R
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · unfold efVZD
    simp only [Pi.pow_apply,Pi.neg_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    dsimp only [EFReadoutInput.b,EFReadoutInput.j,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
    ring
  · filter_upwards [] with y
    unfold EFReadoutInput.output efReadout efVZ phiAux
    simp only [Pi.pow_apply]
    dsimp only [EFReadoutInput.b,EFReadoutInput.j,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
    ring

theorem efReadoutD_metric_actual {A:EFReadoutInput} {u:ℝ} {φddd vdd:ℂ}
    (J:EFMetricPointJets A u φddd vdd) (i j:Fin 4):
    HasDerivAt (fun x=>invariantMetricMatrix (A.output x) i j)
      (invariantMetricMatrix (efReadoutD (A.b u) A.k (A.j u) φddd vdd) i j) u:=by
  by_cases h:i=0∧j=0
  · simpa only [invariantMetricMatrix,efReadoutD,if_pos h] using efVV_deriv J
  by_cases h1:(i=0∧j=1)∨(i=1∧j=0)
  · simpa only [invariantMetricMatrix,efReadoutD,if_neg h,if_pos h1] using efVU_deriv J
  by_cases h2:i=1∧j=1
  · simpa only [invariantMetricMatrix,efReadoutD,if_neg h,if_neg h1,if_pos h2] using efUU_deriv J
  by_cases h3:(i=0∧j=2)∨(i=2∧j=0)
  · simpa only [invariantMetricMatrix,efReadoutD,if_neg h,if_neg h1,if_neg h2,if_pos h3] using
      efVZ_deriv J.toEFMaxwellPointJets
  · simp only [invariantMetricMatrix,if_neg h,if_neg h1,if_neg h2,if_neg h3]
    exact hasDerivAt_const u 0

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
