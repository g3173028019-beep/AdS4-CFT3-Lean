import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellOnShell
/-!
# Actual differentiation of the regular EF Maxwell field

The regular EF displacement computation uses the first
radial derivative of the physical Maxwell one-form, not an
independent algebraic jet. This module establishes the exact
derivatives by the usual calculus rules at each exterior point.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure EFMaxwellPointJets (A:EFReadoutInput) (u:ℝ) (vdd:ℂ):Prop where
  a0:A.a≠0
  q0:A.q≠0
  H0:A.H u≠0
  fD:HasDerivAt A.f (A.b u).fp u
  HD:HasDerivAt A.H (A.b u).Hd u
  HdD:HasDerivAt (fun x=>(A.b x).Hd) (A.b u).Hdd u
  phiD:HasDerivAt A.φ (A.φd u) u
  phidD:HasDerivAt A.φd (A.φdd u) u
  vD:HasDerivAt A.v (A.vd u) u
  vdD:HasDerivAt A.vd vdd u

lemma efGaugeAux_deriv {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>efGaugeAux (A.b x) (A.j x))
      (efGaugeAuxD (A.b u) (A.j u) vdd) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have HD:= (J.HdD.fun_div J.HD J.H0).fun_mul J.phiD
  have P:= x.fun_mul (HD.fun_add J.phidD)
  have V:=((x.fun_mul J.vD).const_mul (4:ℂ)).fun_div J.HD J.H0
  have D:HasDerivAt (fun y:ℝ=>(y:ℂ)*((A.b y).Hd/A.H y*A.φ y+A.φd y)+
        4*(y:ℂ)*A.v y/A.H y-A.vd y/A.a)
      ((1*((A.b u).Hd/A.H u*A.φ u+A.φd u)+(u:ℂ)*
        (((A.b u).Hdd*A.H u-(A.b u).Hd*(A.b u).Hd)/A.H u^2*A.φ u+
          (A.b u).Hd/A.H u*A.φd u+A.φdd u))+
        ((4*(1*A.v u+(u:ℂ)*A.vd u))*A.H u-
          (4*((u:ℂ)*A.v u))*(A.b u).Hd)/A.H u^2-vdd/A.a) u:=by
    apply ((P.fun_add V).fun_sub (J.vdD.div_const A.a)).congr_of_eventuallyEq
    filter_upwards [] with y
    ring
  apply D.congr_deriv
  unfold efGaugeAuxD EFReadoutInput.j
  dsimp only [EFReadoutInput.b]
  field_simp [J.H0]
  ring

lemma efGaugeV_deriv {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>(A.output x).gaugeV)
      (efGaugeVD (A.b u) A.k (A.j u) vdd) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have P:= (J.fD.div_const (A.q^2)).fun_mul (efGaugeAux_deriv J)
  have Q:=((x.fun_mul J.phiD).fun_sub (J.vD.div_const A.a)).const_mul (A.s/A.q^2)
  have R:=(((x.pow 2).const_mul (A.a/2)).fun_mul J.phiD)
  have d:= (P.fun_sub Q).fun_sub R
  have e:(fun y=>(A.output y).gaugeV)=ᶠ[𝓝 u] fun y=>
      A.f y/A.q^2*efGaugeAux (A.b y) (A.j y)-A.s/A.q^2*((y:ℂ)*A.φ y-A.v y/A.a)-
      A.a/2*((y:ℂ)^2)*A.φ y:=by
    filter_upwards [] with y
    unfold EFReadoutInput.output efReadout efGaugeV efGaugeAux EFReadoutInput.j
    dsimp only [EFReadoutInput.b,EFReadoutInput.s,efFrequency]
    ring
  apply (d.congr_of_eventuallyEq e).congr_deriv
  unfold efGaugeVD
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  dsimp only [EFReadoutInput.b,EFReadoutInput.j,EFReadoutInput.s,efFrequency]
  ring

lemma efGaugeU_deriv {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd):
    HasDerivAt (fun x=>(A.output x).gaugeU) (-vdd/A.K) u:=by
  change HasDerivAt (fun x=> -(A.vd x)/A.K) (-vdd/A.K) u
  exact J.vdD.neg.div_const _

/-- Only the two gauge-field slopes are relevant to displacement;
the four other entries serve as zero placeholders, not metric
derivatives. -/
def efMaxwellSlope (A:EFReadoutInput) (u:ℝ) (vdd:ℂ):EFComponents:=
  ⟨0,0,0,0,efGaugeVD (A.b u) A.k (A.j u) vdd,-vdd/A.K⟩

lemma efMaxwellSlope_actual {A:EFReadoutInput} {u:ℝ} {vdd:ℂ}
    (J:EFMaxwellPointJets A u vdd) (i:Fin 4):
    HasDerivAt (fun x=>invariantMaxwellVector (A.output x) i)
      (invariantMaxwellVector (efMaxwellSlope A u vdd) i) u:=by
  fin_cases i
  · exact efGaugeV_deriv J
  · exact efGaugeU_deriv J
  · exact hasDerivAt_const u 0
  · exact hasDerivAt_const u 0

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
