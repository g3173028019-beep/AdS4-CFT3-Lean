import AdS4CFT3.ThermalQuotientHairRadial
import AdS4CFT3.ThermalQuotientEuclideanMetric

/-! The two true Einstein constraints cancel *all* scalar-gradient-square
terms in the drift of the KG equation. This algebraic identity is exact
and applies to any admissible seed. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def qHairForce (g γ t m v dv k u:ℝ):ℝ:=
  ((k-1)*deriv qP u-t*deriv qShapeWeight u+2*m-γ*u*u^(-(5/2):ℝ)*qPotential g v)*qStatic u*dv+
  (k-1)*(9/16)*u^(-(5/2):ℝ)*qStatic u*v+g/4*u^(-(5/2):ℝ)*qStatic u*v^3
lemma exact_kg_drift (g γ t k:ℝ){v:ℝ→ℝ}(V:QGravitySeed v){u:ℝ}(U:u∈Ioo (0:ℝ) 1)(D:DifferentiableAt ℝ (deriv v) u)
    (K:qAreaP t u-2*u*qAreaMass g γ t v u=k*qP u):
    qStatic u*qAreaKG g t (qAreaMass g γ t v) (qSolvedLapse γ v) v u=
    k*(qStatic u*qLinear v u)-qHairForce g γ t (qAreaMass g γ t v u) (v u) (deriv v u) k u:=by
  rw[qAreaKG_eval g t U.1 (qAreaMass_jet g γ t V U).differentiableAt (qSolvedLapse_jet V γ U).differentiableAt D,(qAreaMass_jet g γ t V U).deriv,(qSolvedLapse_jet V γ U).deriv]
  unfold qSeedNorm qAreaLoad qShapeLinear qLinear qHairForce qAreaP at *
  linear_combination (qStatic u*deriv (deriv v) u)*K
lemma qHairPscale {u:ℝ}(U:0<u):u*sqrt u*deriv qP u= -(1+u)/2:=by
  have E:u^(3/2:ℝ)=u*sqrt u:=by rw[show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add U,Real.rpow_one,Real.sqrt_eq_rpow]
  rw[←E];exact (qP_scale U).2
lemma qHairBdrift {u:ℝ}(U:0<u):qShapeB u*deriv qP u-deriv qShapeWeight u= -(qP u)*qShapeBD u:=by
  have E:qShapeWeight=ᶠ[𝓝 u] fun x=>qShapeB x*qP x:=by filter_upwards[Ioi_mem_nhds U] with x X using (qShapeB_flux X).symm
  rw[((qShapeB_jet U).fun_mul (qP_jet U).differentiableAt.hasDerivAt |>.congr_of_eventuallyEq E).deriv];ring
lemma qHairSU {u:ℝ}(U:0<u):u^(-(5/2):ℝ)*qStatic u^2=qRed u^2/u:=by
  rw[(qRadialFactors U).2.1,(qRadialFactors U).2.2];field_simp[U.ne',(Real.sqrt_pos.mpr U).ne'] <;> ring
lemma qHairFF {u:ℝ}(U:0<u):qStatic u*deriv qStatic u=qPosX u*qLogSlope u:=by
  rw[qLogSlope,qPosX];have Q:= (qRadialFactors U).2.2;field_simp[(qStatic_pos U).ne'];linear_combination deriv qStatic u*Q
lemma qHairQ {u:ℝ}(U:0<u):u^(-(5/2):ℝ)*qStatic u^4=2*qQuarticDensity u:=by linarith[qQuartic_weight U]
lemma qHairLinear (a:ℝ)(z:QProfile){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    qStatic u*qLinear (qHairField a z) u=a^3*(qZW u*qEvaluate z u):=by
  let v:=qHairField a z;have V:=(qFromRatio_jet (qHairH_reg a z) ⟨U.1,U.2.le⟩).differentiableAt
  have K:=qWronskian_KG qStatic v U.1 (qStatic_diff U.1) (qStatic_diff2 U.1) V (qHairField_diff2 a z U)
  rw[qStatic_KG U,mul_zero,sub_zero,show deriv (qWronskian qStatic v) u=_ from (qHairW_jet a z U).deriv,←qLinear_scale v U.1] at K
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos U.1 (3/2:ℝ)).ne';linear_combination K
#print axioms exact_kg_drift
end
end AdS4CFT3.Scalar.Thermal
