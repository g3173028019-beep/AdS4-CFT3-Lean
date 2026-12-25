import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricSlope
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellActualSlope
/-!
# Actual differentiation of the regular EF metric coefficients

All derivatives are true pointwise derivatives of the RN
profiles, using the exact radial f′, H′, H″ identities.
The decomposition into four coefficient functions keeps the
rational algebra finite and avoids divisions by f.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure EFMetricPointJets (A:EFReadoutInput) (u:ℝ) (φddd vdd:ℂ)
    extends EFMaxwellPointJets A u vdd:Prop where
  fpD:HasDerivAt (fun x=>(A.b x).fp) (A.b u).fpp u
  phiddD:HasDerivAt A.φdd φddd u

lemma factor_derivative (A:EFReadoutInput) (u:ℝ):
    HasDerivAt (fun x=>radialFactor (A.b x)) (factorD (A.b u)) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  change HasDerivAt (fun y:ℝ=>1+4*(y:ℂ)^2/A.q^2) (8*(u:ℂ)/A.q^2) u
  apply ((((x.pow 2).const_mul 4).div_const (A.q^2)).const_add 1).congr_deriv
  norm_num
  ring

lemma vvPhiDCoef_deriv {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>vvPhiDCoef (A.b x) A.k) (vvPhiDCoefD (A.b u) A.k) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have R:=factor_derivative A u
  have D:=((x.const_mul (2*A.s)).div_const A.K).fun_sub
    ((((J.fD.fun_mul R).const_mul (2:ℂ))).fun_div J.HD J.H0)
  have E:(fun y=>vvPhiDCoef (A.b y) A.k)=ᶠ[𝓝 u] fun y:ℝ=>
      2*A.s*(y:ℂ)/A.K-2*(A.f y*radialFactor (A.b y))/A.H y:=by
    filter_upwards [] with y
    unfold vvPhiDCoef
    dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
    try simp only [Pi.pow_apply]
    ring
  apply (D.congr_of_eventuallyEq E).congr_deriv
  unfold vvPhiDCoefD
  dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
  field_simp [J.H0]
  ring

lemma vvPhiCoef_deriv {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>vvPhiCoef (A.b x) A.k) (vvPhiCoefD (A.b u)) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have R:=factor_derivative A u
  have N:=(((x.pow 2).const_mul (4*A.a)).const_add A.K).fun_div J.HD J.H0
  have Z:=x.fun_mul (N.const_add (1:ℂ))
  have W:=((((J.fD.fun_mul R).fun_mul J.HdD).const_mul (2:ℂ))).fun_div
    (J.HD.pow 2) (pow_ne_zero 2 J.H0)
  have D:= (Z.const_add (2*A.s/A.K)).fun_sub W
  have E:(fun y=>vvPhiCoef (A.b y) A.k)=ᶠ[𝓝 u] fun y:ℝ=>
      2*A.s/A.K+(y:ℂ)*(1+(A.K+4*A.a*((fun z:ℝ=>(z:ℂ))^2) y)/A.H y)-
        2*(A.f y*radialFactor (A.b y)*(A.b y).Hd)/(A.H^2) y:=by
    filter_upwards [] with y
    unfold vvPhiCoef
    try simp only [Pi.pow_apply]
    dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
    ring
  apply (D.congr_of_eventuallyEq E).congr_deriv
  unfold vvPhiCoefD
  simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K]
  field_simp [J.H0]
  ring

lemma vvVCoef_deriv {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>vvVCoef (A.b x)) (vvVCoefD (A.b u)) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have R:=factor_derivative A u
  have D:=(((x.pow 2).const_mul (-4:ℂ)).fun_div J.HD J.H0).fun_sub
    (((J.fD.fun_mul R).const_mul (8:ℂ)).fun_div (J.HD.pow 2) (pow_ne_zero 2 J.H0))
  have E:(fun y=>vvVCoef (A.b y))=ᶠ[𝓝 u] fun y:ℝ=>
      -4*(y:ℂ)^2/A.H y-8*(A.f y*radialFactor (A.b y))/(A.H y)^2:=by
    filter_upwards [] with y
    unfold vvVCoef
    dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
    try simp only [Pi.pow_apply]
    ring
  apply (D.congr_of_eventuallyEq E).congr_deriv
  unfold vvVCoefD
  simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K]
  field_simp [J.H0]
  ring

lemma vvVDCoef_deriv {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>vvVDCoef (A.b x)) (vvVDCoefD (A.b u)) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have K0:A.K≠0:=mul_ne_zero J.a0 (pow_ne_zero 2 J.q0)
  have D:=(((J.fD.fun_mul x).const_mul (8:ℂ))).fun_div
    (J.HD.mul_const A.K) (mul_ne_zero J.H0 K0)
  have E:(fun y=>vvVDCoef (A.b y))=ᶠ[𝓝 u] fun y:ℝ=>
      8*(A.f y*(y:ℂ))/(A.H y*A.K):=by
    filter_upwards [] with y
    unfold vvVDCoef
    dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K,EFReadoutInput.s,efFrequency]
    try simp only [Pi.pow_apply]
    ring
  apply (D.congr_of_eventuallyEq E).congr_deriv
  unfold vvVDCoefD
  dsimp only [EFReadoutInput.b,EFReadoutInput.K,Background.K]
  field_simp [J.H0,J.a0,J.q0] <;> ring

theorem vvPart_derivative {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>efVVPart (A.b x) A.k (A.j x)) (efVVPartD (A.b u) A.k (A.j u) vdd) u:=by
  have D:=(((vvPhiDCoef_deriv J).fun_mul J.phidD).fun_add
    ((vvPhiCoef_deriv J).fun_mul J.phiD)).fun_add
    (((vvVCoef_deriv J).fun_mul J.vD).fun_add ((vvVDCoef_deriv J).fun_mul J.vdD))
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · unfold efVVPartD EFReadoutInput.j
    ring
  · filter_upwards [] with x
    rw [vvPart_split]
    unfold EFReadoutInput.j
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
