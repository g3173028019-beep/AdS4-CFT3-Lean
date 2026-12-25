import AdS4CFT3.HydroElectricRNVectorDiffusionDictionary
/-!
# The general thermal force as a measurable variation of the RN equation of state

Away from extremality (m,n) are independent thermodynamic chart variables.
For arbitrary simultaneous gradients p=∂ₓm, ν=∂ₓn, the scalar force
T∂ₓ(μ/T) equals (ν−2np/(3m))/χ. The nontrivial coefficient subtracts
a pure conformal change of scale, not a density gradient by fiat.
-/
noncomputable section
set_option maxHeartbeats 345000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
open AdS4CFT3.Planar.Hydro.Charge Physical

def m0 (q h:ℝ):ℝ:=(1+q^2)*h^3
def massGradient (q h dq dh:ℝ):ℝ:=2*q*h^3*dq+3*(1+q^2)*h^2*dh
def chargeGradient (q h dq dh:ℝ):ℝ:=2*h^2*dq+4*q*h*dh
def forceValue (q h dq:ℝ):ℝ:=2*h*(3+q^2)*dq/(3-q^2)
def qSlope (q h p ν:ℝ):ℝ:=(3*(1+q^2)*h^2*ν-4*q*h*p)/(2*(3-q^2)*h^4)
def hSlope (q h p ν:ℝ):ℝ:=(p-q*h*ν)/((3-q^2)*h^2)
def linearPath (x dx t:ℝ):ℝ:=x+t*dx
def thermalPath (q h dq dh t:ℝ):ℝ:=
    Thermo.temp q h*(Thermo.chemical (linearPath q dq t) (linearPath h dh t)/
      Thermo.temp (linearPath q dq t) (linearPath h dh t))

@[simp] theorem linear_origin (x dx:ℝ):linearPath x dx 0=x:=by simp [linearPath]
theorem linear_slope (x dx:ℝ):HasDerivAt (linearPath x dx) dx 0:=by
  apply (((hasDerivAt_id' (0:ℝ)).mul_const dx).const_add x).congr_deriv;ring

theorem actual_state_gradients (q h dq dh:ℝ):
    HasDerivAt (fun t=>m0 (linearPath q dq t) (linearPath h dh t)) (massGradient q h dq dh) 0 ∧
    HasDerivAt (fun t=>number (linearPath q dq t) (linearPath h dh t)) (chargeGradient q h dq dh) 0:=by
  have Q:=linear_slope q dq;have H:=linear_slope h dh
  constructor
  · apply (((Q.fun_pow 2).const_add 1).fun_mul (H.fun_pow 3)).congr_deriv
    simp only [linear_origin];unfold massGradient;ring
  · apply ((Q.const_mul 2).fun_mul (H.fun_pow 2)).congr_deriv
    simp only [linear_origin];unfold chargeGradient;ring

theorem actual_force {q h:ℝ} (hot:q^2<3) (hp:0<h) (dq dh:ℝ):
    HasDerivAt (thermalPath q h dq dh) (forceValue q h dq) 0:=by
  have Q:=linear_slope q dq;have H:=linear_slope h dh
  have d:3-(linearPath q dq 0)^2≠0:=by simpa using (sub_pos.mpr hot).ne'
  have Z:HasDerivAt (fun t=>Thermo.temp q h*(8*Real.pi*linearPath q dq t/(3-(linearPath q dq t)^2))) (forceValue q h dq) 0:=by
    apply (((Q.const_mul (8*Real.pi)).fun_div ((Q.fun_pow 2).const_sub 3) d).const_mul (Thermo.temp q h)).congr_deriv
    simp only [linear_origin];unfold Thermo.temp forceValue;field_simp [Real.pi_ne_zero,(sub_pos.mpr hot).ne'] <;>ring
  apply Z.congr_of_eventuallyEq
  have hnear:∀ᶠ t in 𝓝 (0:ℝ),0<linearPath h dh t:=H.continuousAt.eventually (Ioi_mem_nhds (by simpa using hp))
  have qnear:∀ᶠ t in 𝓝 (0:ℝ),(linearPath q dq t)^2<3:=(Q.fun_pow 2).continuousAt.eventually (Iio_mem_nhds (by simpa using hot))
  filter_upwards [hnear,qnear] with t ht qt
  unfold thermalPath Thermo.chemical Thermo.temp
  field_simp [ht.ne',(sub_pos.mpr qt).ne',Real.pi_ne_zero] <;>ring

theorem pressure_charge_chart {q h:ℝ} (hot:q^2<3) (hp:0<h) (p ν:ℝ) :
    massGradient q h (qSlope q h p ν) (hSlope q h p ν)=p ∧
    chargeGradient q h (qSlope q h p ν) (hSlope q h p ν)=ν := by
  unfold massGradient chargeGradient qSlope hSlope;constructor <;>
    field_simp [hp.ne',(sub_pos.mpr hot).ne'] <;>ring

theorem measured_force_decomposition {q h:ℝ} (hot:q^2<3) (hp:0<h) (p ν:ℝ):
    let f:=thermalPath q h (qSlope q h p ν) (hSlope q h p ν)
    ν-2*number q h*p/(3*m0 q h)=tangentSus q h 1*deriv f 0 := by
  dsimp only;rw [(actual_force hot hp _ _).deriv]
  have χ:=Thermo.susceptibility_is_measured (Q:=q) (g:=1) hp one_ne_zero hot
  unfold tangentSus;rw [χ.1]
  unfold Thermo.susceptibility forceValue qSlope number m0
  field_simp [hp.ne',(sub_pos.mpr hot).ne',show 1+q^2≠0 by positivity,show 3+q^2≠0 by positivity] <;>ring

/-- Subtracting convective acceleration changes the geometric response's
unit electric term into the incoherent conductivity. -/
theorem electric_identity {q h:ℝ} (hp:0<h):
    1-2*(number q h)^2*diffusion q h/(3*m0 q h)=(DC.h (q^2))^2 := by
  rw [(diffusion_value q hp).1];unfold number m0 DC.h
  field_simp [hp.ne',show 1+q^2≠0 by positivity] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Driven
