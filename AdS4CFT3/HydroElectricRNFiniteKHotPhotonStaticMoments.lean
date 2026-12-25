import AdS4CFT3.HydroElectricRNFiniteKHotPhotonMomentumWronskian
/-!
# Exact static optical polynomial moments entering the true momentum derivative

For γ=4a/[3(1+a)], the static normalized optical field
X=1−γu has ∫X²=1−γ+γ²/3 and
∫uX²=1/2−2γ/3+γ²/4. The negative root derivative
contributes −γ times the second moment. Their precise
sum controls the physical incoherent diffusive coefficient.
-/
noncomputable section
open Real Complex Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HomogeneousStatic HomogeneousOptical

lemma staticX_C (a:ℝ):Continuous (staticX a):=
  continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)

lemma static_weighted_zero (a:ℝ):
    weightedOpticalMoment a 0 (staticX a)=1-(gamma a:ℂ)+(gamma a:ℂ)^2/3:=by
  let g:ℂ:=(gamma a:ℂ)
  let P:=fun u:ℝ=>(u:ℂ)-g*(u:ℂ)^2+g^2*(u:ℂ)^3/3
  have D:∀u:ℝ,HasDerivAt P ((u:ℂ)^0*staticX a u*staticX a u) u:=by
    intro u
    have U:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    apply ((U.fun_sub ((U.fun_pow 2).const_mul g)).fun_add
      (((U.fun_pow 3).const_mul (g^2)).div_const 3)).congr_deriv
    unfold staticX g
    ring
  have C:Continuous (fun u:ℝ=>(u:ℂ)^0*staticX a u*staticX a u):=
    ((Complex.continuous_ofReal.pow 0).mul (staticX_C a)).mul (staticX_C a)
  unfold weightedOpticalMoment
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>D u) (C.intervalIntegrable _ _)]
  simp [P,g]

lemma static_weighted_one (a:ℝ):
    weightedOpticalMoment a 1 (staticX a)=1/2-2*(gamma a:ℂ)/3+(gamma a:ℂ)^2/4:=by
  let g:ℂ:=(gamma a:ℂ)
  let P:=fun u:ℝ=>(u:ℂ)^2/2-2*g*(u:ℂ)^3/3+g^2*(u:ℂ)^4/4
  have D:∀u:ℝ,HasDerivAt P ((u:ℂ)^1*staticX a u*staticX a u) u:=by
    intro u
    have U:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    apply ((((U.fun_pow 2).div_const 2).fun_sub
      (((U.fun_pow 3).const_mul (2*g)).div_const 3)).fun_add
      (((U.fun_pow 4).const_mul (g^2)).div_const 4)).congr_deriv
    unfold staticX g
    ring
  have C:Continuous (fun u:ℝ=>(u:ℂ)^1*staticX a u*staticX a u):=
    ((Complex.continuous_ofReal.pow 1).mul (staticX_C a)).mul (staticX_C a)
  unfold weightedOpticalMoment
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>D u) (C.intervalIntegrable _ _)]
  simp [P,g]

def opticalMomentumCoefficient (a:ℝ):ℂ:=
  1-(gamma a:ℂ)/2-(gamma a:ℂ)^2/3+(gamma a:ℂ)^3/4

lemma optical_momentum_coefficient_from_moments (a:ℝ):
    weightedOpticalMoment a 0 (staticX a)+(gamma a:ℂ)*weightedOpticalMoment a 1 (staticX a)=
      opticalMomentumCoefficient a:=by
  rw [static_weighted_zero,static_weighted_one]
  unfold opticalMomentumCoefficient
  ring

def opticalIncoherentResidue (a:ℝ):ℂ:=(1-(gamma a:ℂ))^2

lemma optical_frequency_coeff (a:ℝ):
    1-2*(1-(gamma a:ℂ))*staticX a 1-2*(gamma a:ℂ)*(∫u in (0:ℝ)..1,staticX a u)=
      -opticalIncoherentResidue a:=by
  unfold opticalIncoherentResidue
  let P:=fun u:ℝ=>(u:ℂ)-(gamma a:ℂ)*(u:ℂ)^2/2
  have D:∀u:ℝ,HasDerivAt P (staticX a u) u:=by
    intro u
    have U:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    apply (U.fun_sub (((U.fun_pow 2).const_mul (gamma a:ℂ)).div_const 2)).congr_deriv
    unfold staticX
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>D u) ((staticX_C a).intervalIntegrable _ _)]
  simp [staticX,P] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
