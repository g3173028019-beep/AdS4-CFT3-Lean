import AdS4CFT3.ThermalHairPolarDynamicConstraintTangent
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Actual radial propagation of the diagonal Einstein constraint

The algebraic tangent identity is now a differential equation for
the true diagonal residual of any five-row wave on a smooth
Einstein–KG background. Hence the constraint is not a missing radial
equation: an initial zero is propagated once the usual scalar ODE
uniqueness or integrating factor is applied.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

variable {R : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam z : ℂ}

structure ConstraintGeometry (R : ℝ) (d s Z p b M : ℝ→ℂ) (γ : ℂ):Prop where
  radius : 0<R
  nonzeroSpeed : ∀r>R,s r≠0
  lapse : ∀r>R,HasDerivAt d (lapseJet r (d r) (p r) γ) r
  speed : ∀r>R,HasDerivAt s (speedJet r (s r) (Z r) (p r) γ) r
  redshift : ∀r>R,HasDerivAt Z (redshiftJet r (d r) (s r) (p r) γ) r
  gradient : ∀r>R,HasDerivAt p (scalarGradientJet r (d r) (s r) (Z r) (p r) (b r) γ) r
  force : ∀r>R,HasDerivAt b (M r*p r) r

theorem covector_jet (G : ConstraintGeometry R d s Z p b M γ)
    (zn : z≠0) {r : ℝ} (hr : R<r):
    ∀i,HasDerivAt (fun t : ℝ=>diagonalCovector t (d t) (s t) (Z t) (p t) (b t) γ lam z i)
      (covectorDirection r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z i) r:=by
  have j:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
  have sn:=G.nonzeroSpeed r hr
  have jd:=G.lapse r hr;have js:=G.speed r hr;have jZ:=G.redshift r hr
  have jp:=G.gradient r hr;have jb:=G.force r hr
  have t2:HasDerivAt (fun t : ℝ=>(t:ℂ)^2) (2*(r:ℂ)) r:=by
    apply (j.fun_pow 2).congr_deriv;ring
  intro i
  fin_cases i
  · have A:=(jZ.fun_div (j.const_mul (2:ℂ)) (mul_ne_zero (by norm_num) rn))
    have B:=((jd.const_mul lam).fun_div (t2.const_mul (2:ℂ)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 rn)))
    have C:=js.fun_div t2 (pow_ne_zero 2 rn)
    have D:=(((jp.fun_pow 2).fun_mul js).const_mul γ)
    convert (((A.fun_add B).fun_sub C).fun_add D) using 1 <;> first | (funext x;dsimp [diagonalCovector,pack];ring) | (dsimp [covectorDirection,pack];field_simp [rn] <;> ring)
  · have A:=((jd.fun_mul jZ).const_mul lam).fun_div (t2.const_mul (4*z)) (mul_ne_zero (mul_ne_zero (by norm_num) zn) (pow_ne_zero 2 rn))
    have B:=(hasDerivAt_const r z).fun_div j rn
    convert A.fun_add B using 1 <;> first | (funext x;dsimp [diagonalCovector,pack];ring) | (dsimp [covectorDirection,pack];field_simp [rn,zn] <;> ring)
  · have A:=jZ.fun_div (js.const_mul (2:ℂ)) (mul_ne_zero (by norm_num) sn)
    have B:=(hasDerivAt_const r (1:ℂ)).fun_div j rn
    have C:= (hasDerivAt_const r (2*z^2)).fun_div js sn
    have D:=(jd.const_mul (lam+2)).fun_div t2 (pow_ne_zero 2 rn)
    convert (((jZ.fun_mul (A.fun_sub B)).fun_sub C).fun_sub D) using 1 <;> first | (funext x;dsimp [diagonalCovector,pack];ring) | (dsimp [covectorDirection,pack];field_simp [rn,sn] <;> ring)
  · have A:=(jZ.fun_mul jp).const_mul (-γ)
    have B:=(jd.fun_mul jb).const_mul (2*γ)
    have C:=((js.fun_mul jp).const_mul (4*γ)).fun_div j rn
    convert (A.fun_add B).fun_sub C using 1 <;> first | (funext x;dsimp [diagonalCovector,pack];ring) | (dsimp [covectorDirection,pack];field_simp [rn] <;> ring)
  · have A:=(jp.const_mul (-2*γ)).fun_div t2 (pow_ne_zero 2 rn)
    change HasDerivAt (fun t : ℝ=>-2*γ*p t/(t:ℂ)^2) _ r
    apply A.congr_deriv
    dsimp [covectorDirection,pack];field_simp [rn] <;> ring

theorem dot_jet {a w : ℝ→Cell} {A W : Cell} {r : ℝ}
    (ja : ∀i,HasDerivAt (fun t=>a t i) (A i) r)
    (jw : ∀i,HasDerivAt (fun t=>w t i) (W i) r):
    HasDerivAt (fun t=>dot (a t) (w t)) (dot A (w r)+dot (a r) W) r:=by
  have J(i : Fin 5):= (ja i).fun_mul (jw i)
  apply (((((J 0).fun_add (J 1)).fun_add (J 2)).fun_add (J 3)).fun_add (J 4)).congr_deriv
  dsimp [dot];ring

theorem actual_constraint_residual_jet (G : ConstraintGeometry R d s Z p b M γ)
    (zn : z≠0) {w : ℝ→Cell} {r : ℝ} (hr : R<r)
    (wave : ∀i,HasDerivAt (fun t=>w t i)
      (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r) i) r):
    HasDerivAt (fun t : ℝ=>diagonal t (d t) (s t) (Z t) (p t) (b t) γ lam z (w t))
      (constraintRate r (s r) (Z r) (p r) γ*diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)) r:=by
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne'
  have sn:=G.nonzeroSpeed r hr
  have J:=dot_jet (covector_jet (lam:=lam) G (z:=z) zn hr) wave
  have I:=J.congr_deriv (constraint_tangent_identity rn sn zn (d r) (Z r) (p r) (b r) (M r) γ lam (w r))
  apply I.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact residual_covector_exact (Complex.ofReal_ne_zero.mpr (G.radius.trans ht).ne')
    (G.nonzeroSpeed t ht) zn (d t) (Z t) (p t) (b t) γ lam (w t)

#print axioms covector_jet
#print axioms actual_constraint_residual_jet
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
