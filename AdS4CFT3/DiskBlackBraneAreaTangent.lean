import AdS4CFT3.DiskBlackBraneAreaChart

/-!
# Second-order density of the regular entropy chart at vacuum

An explicit derivative is only taken along the linear tangent surface;
the stability estimate separately controls the nonlinear solution.
Integration produces the distinguished dimensionless coefficient -1/280.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def firstD (t : ℝ) : ℝ := ang t*t*(3*diskLinearHeight t/2+3*ang t*t^3/8)
def quadraticDensity (t : ℝ) : ℝ := firstD t+(diskLinearCharge t)^2*(ang t*t^2/128)

theorem rootFactor_one : rootFactor 1=1/2 := by norm_num [rootFactor]

theorem rootFactor_d : HasDerivAt rootFactor (-3/8) 1 := by
  have I := (hasDerivAt_const (1:ℝ) (1:ℝ)).fun_div (hasDerivAt_id' (1:ℝ)) one_ne_zero
  have S := I.sqrt (by norm_num : (1:ℝ)/1≠0)
  have D := (hasDerivAt_id' (1:ℝ)).fun_mul (S.add_const 1)
  apply ((hasDerivAt_const (1:ℝ) (1:ℝ)).fun_div D (by norm_num)).congr_deriv
  norm_num

theorem tangent_areaD_d (t : ℝ) :
    HasDerivAt (fun m=>areaD (t,m,tangentState m t)) (firstD t) 0 := by
  let u := diskLinearHeight t
  let w := diskLinearCharge t
  let k (m : ℝ) := m*exp (3*(m*u))*t^3
  let g (m : ℝ) := 1-ang t*k m-(1-k m)*ang t*(t^2*(m*w/8))^2
  have dm := hasDerivAt_id' (0:ℝ)
  have dE : HasDerivAt (fun m:ℝ=>exp (3*(m*u))) (3*u) 0 := by
    apply (((dm.mul_const u).const_mul 3).exp).congr_deriv
    simp
  have dk : HasDerivAt k (t^3) 0 := by
    apply ((dm.fun_mul dE).mul_const (t^3)).congr_deriv; simp
  have k0 : k 0=0 := by simp [k]
  have g0 : g 0=1 := by simp [g,k0]
  have dg : HasDerivAt g (-ang t*t^3) 0 := by
    apply (((dk.const_mul (ang t)).const_sub 1).fun_sub (((dk.const_sub 1).mul_const (ang t)).fun_mul
      ((((dm.mul_const w).div_const 8).const_mul (t^2)).fun_pow 2))).congr_deriv
    simp [k0]
  have r := (show HasDerivAt rootFactor (-3/8) (g 0) by rw [g0]; exact rootFactor_d).comp 0 dg
  change HasDerivAt (fun m=>ang t*t*exp (3*(m*u))*rootFactor (g m)) (firstD t) 0
  apply ((dE.const_mul (ang t*t)).fun_mul r).congr_deriv
  simp only [Function.comp_apply,g0,rootFactor_one]
  simp only [zero_mul,mul_zero,exp_zero,mul_one]
  unfold firstD u; ring

theorem tangent_areaD_slope (t : ℝ) :
    Tendsto (fun m=>(areaD (t,m,tangentState m t)-vacuumDensity t)/m) (𝓝[>] (0:ℝ)) (𝓝 (firstD t)) := by
  have L := (tangent_areaD_d t).tendsto_slope_zero_right
  have v : areaD (t,0,tangentState 0 t)=vacuumDensity t := by
    simpa only [tangentState,zero_mul,areaCoeffs,Prod.fst] using congrArg Prod.fst (area_vacuum t)
  simpa only [zero_add,smul_eq_mul,v,div_eq_inv_mul] using L

theorem vacuumDensity_integral : (∫t in (0:ℝ)..1,vacuumDensity t)=1/8 := by
  let f (t : ℝ) := t^2/4-t^4/8
  have D (t : ℝ) : HasDerivAt f (vacuumDensity t) t := by
    apply ((((hasDerivAt_id' t).fun_pow 2).div_const 4).fun_sub (((hasDerivAt_id' t).fun_pow 4).div_const 8)).congr_deriv
    unfold vacuumDensity ang; ring
  have cf : Continuous vacuumDensity := by unfold vacuumDensity ang; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (cf.intervalIntegrable _ _)]
  norm_num [f]

theorem quadraticDensity_integral : (∫t in (0:ℝ)..1,quadraticDensity t)= -1/280 := by
  let f (t : ℝ) := (3*t^3-(3/5)*t^5-(69/7)*t^7+7*t^9)/128
  have D (t : ℝ) : HasDerivAt f (quadraticDensity t) t := by
    let d := hasDerivAt_id' t
    apply ((((((d.fun_pow 3).const_mul 3).fun_sub ((d.fun_pow 5).const_mul (3/5))).fun_sub
      ((d.fun_pow 7).const_mul (69/7))).fun_add ((d.fun_pow 9).const_mul 7)).div_const 128).congr_deriv
    unfold quadraticDensity firstD diskLinearHeight diskLinearCharge ang; ring
  have cf : Continuous quadraticDensity := by unfold quadraticDensity firstD diskLinearHeight diskLinearCharge ang; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) (cf.intervalIntegrable _ _)]
  norm_num [f]

#print axioms tangent_areaD_slope
#print axioms quadraticDensity_integral
end AdS4CFT3.DiskThermal.BlackBrane
