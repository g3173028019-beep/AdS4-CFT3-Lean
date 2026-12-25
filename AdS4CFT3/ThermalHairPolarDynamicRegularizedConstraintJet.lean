import AdS4CFT3.ThermalHairPolarDynamicRegularizedConstraintTangent
import AdS4CFT3.ThermalHairPolarDynamicConstraintPropagation

/-!
# Actual regularized diagonal constraint jet including zero frequency

Differentiate the frequency-regularized covector along
the real radial parameter and the genuine background
jets. Together with the exact polynomial tangent
identity, the physical diagonal residual obeys the same
first-order homogeneous scalar ODE at all q including 0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex
open scoped Topology

theorem regular_covector_jet {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ l q:ℂ}
    (G:ConstraintGeometry R d s Z p b M γ) {r:ℝ} (hr:R<r):
    ∀i,HasDerivAt (fun t:ℝ=>regularCovector t (d t) (s t) (Z t) (p t) (b t) γ l q i)
      (regularCovectorDirection r (d r) (s r) (Z r) (p r) (b r) (M r) γ l q i) r:=by
  have j:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
  have sn:=G.nonzeroSpeed r hr
  have jd:=G.lapse r hr;have js:=G.speed r hr;have jZ:=G.redshift r hr
  have jp:=G.gradient r hr;have jb:=G.force r hr
  have t2:HasDerivAt (fun t:ℝ=>(t:ℂ)^2) (2*(r:ℂ)) r:=by
    apply (j.fun_pow 2).congr_deriv;ring
  intro i
  fin_cases i
  · have A:=(jZ.fun_div (j.const_mul (2:ℂ)) (mul_ne_zero (by norm_num) rn))
    have B:=((jd.const_mul l).fun_div (t2.const_mul (2:ℂ)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 rn)))
    have C:=js.fun_div t2 (pow_ne_zero 2 rn)
    have D:=(((jp.fun_pow 2).fun_mul js).const_mul γ)
    convert (((A.fun_add B).fun_sub C).fun_add D) using 1 <;> first | (funext x;dsimp [regularCovector,pack];ring) | (dsimp [regularCovectorDirection,pack];field_simp [rn] <;> ring)
  · have A:=((jd.fun_mul jZ).const_mul l).fun_div (t2.const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 rn))
    have B:=(hasDerivAt_const r q).fun_div j rn
    convert A.fun_add B using 1 <;> first | (funext x;dsimp [regularCovector,pack];ring) | (dsimp [regularCovectorDirection,pack];field_simp [rn] <;> ring)
  · have A:=jZ.fun_div (js.const_mul (2:ℂ)) (mul_ne_zero (by norm_num) sn)
    have B:=(hasDerivAt_const r (1:ℂ)).fun_div j rn
    have C:=(hasDerivAt_const r (2*q)).fun_div js sn
    have D:=(jd.const_mul (l+2)).fun_div t2 (pow_ne_zero 2 rn)
    convert (((jZ.fun_mul (A.fun_sub B)).fun_sub C).fun_sub D) using 1 <;> first | (funext x;dsimp [regularCovector,pack];ring) | (dsimp [regularCovectorDirection,pack];field_simp [rn,sn] <;> ring)
  · have A:=(jZ.fun_mul jp).const_mul (-γ)
    have B:=(jd.fun_mul jb).const_mul (2*γ)
    have C:=((js.fun_mul jp).const_mul (4*γ)).fun_div j rn
    convert (A.fun_add B).fun_sub C using 1 <;> first | (funext x;dsimp [regularCovector,pack];ring) | (dsimp [regularCovectorDirection,pack];field_simp [rn] <;> ring)
  · have A:=((jp.fun_div t2 (pow_ne_zero 2 rn)).const_mul (-2*γ))
    convert A using 1 <;> first | (funext t;dsimp [regularCovector,pack];ring) | (dsimp [regularCovectorDirection,pack];field_simp [rn] <;> ring)

theorem actual_regular_constraint_residual_jet {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ l q:ℂ}
    (G:ConstraintGeometry R d s Z p b M γ) {u:ℝ→Cell} {r:ℝ} (hr:R<r)
    (wave:HasDerivAt u (regularVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ l q (u r)) r):
    HasDerivAt (fun t:ℝ=>regularConstraint t (d t) (s t) (Z t) (p t) (b t) γ l q (u t))
      (constraintRate r (s r) (Z r) (p r) γ*regularConstraint r (d r) (s r) (Z r) (p r) (b r) γ l q (u r)) r:=by
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
  have sn:=G.nonzeroSpeed r hr
  have J:=dot_jet (regular_covector_jet (l:=l) (q:=q) G hr) (hasDerivAt_pi.mp wave)
  have I:=J.congr_deriv (regular_constraint_tangent_identity rn sn (d r) (Z r) (p r) (b r) (M r) γ l q (u r))
  apply I.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact regular_residual_covector_exact (Complex.ofReal_ne_zero.mpr (G.radius.trans ht).ne')
    (G.nonzeroSpeed t ht) (d t) (Z t) (p t) (b t) γ l q (u t)

#print axioms actual_regular_constraint_residual_jet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
