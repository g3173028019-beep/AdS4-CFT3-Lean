import AdS4CFT3.ThermalFrequencies
import AdS4CFT3.ThermalModePolynomial
import AdS4CFT3.ThermalFieldRegular
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual quasinormal wave functions, not merely poles of a continued ratio.
Each mode solves bulk KG, has a nonzero smooth future-horizon datum, and
has a pure boundary Frobenius branch at the independently derived frequency.
Both quantizations are represented by the sign of s. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Filter Set Polynomial
open scoped Topology
noncomputable section

def qB (n:ℕ)(xi:ℝ):ℂ:= -(n:ℂ)-I*(xi:ℂ)
def qC (s:ℝ):ℂ:=1+(s:ℂ)
def qPoly (n:ℕ)(s xi:ℝ):ℂ[X]:=modePoly n (qB n xi) (qC s)
def qField (n:ℕ)(s xi:ℝ)(u:ℝ):ℂ:=radialWeight (horizonExp (qnm n s xi)) (betaMinus (-s)) u*radialPoly (qPoly n s xi) u

lemma alternate_a (s xi:ℝ)(z:ℂ):aMode (-s) xi z=aMode s xi z+(s:ℂ):=by unfold aMode gaussA betaMinus;push_cast;ring
lemma alternate_b (s xi:ℝ)(z:ℂ):bMode (-s) xi z=bMode s xi z+(s:ℂ):=by unfold bMode gaussB betaMinus;push_cast;ring

/-- The ratio under exchanging the two quantizations is the reciprocal,
including their exchanged meromorphic zeros/poles under mathlib's totalization. -/
theorem quantization_reciprocity (s xi:ℝ)(z:ℂ):green (-s) xi z=(green s xi z)⁻¹:=by
  unfold green;rw[alternate_a,alternate_b];push_cast;simp only[add_neg_cancel_right,neg_neg,div_eq_mul_inv,mul_inv,inv_inv];ring

lemma q_arguments (n:ℕ)(s xi:ℝ):gaussA (qnm n s xi) (betaMinus (-s)) xi= -(n:ℂ) ∧
    gaussB (qnm n s xi) (betaMinus (-s)) xi=qB n xi:=by
  change aMode (-s) xi _=_ ∧ bMode (-s) xi _=_
  obtain ⟨V,W⟩:=arguments_at_qnm n s xi
  rw[alternate_a,alternate_b,V,W];unfold qB;constructor <;> ring

private lemma c_nonzero {s:ℝ}(hs:-1<s)(j:ℕ):qC s+(j:ℂ)≠0:=by
  intro h;have E:=congrArg Complex.re h;simp[qC] at E;linarith [Nat.cast_nonneg (α:=ℝ) j]
private lemma c_horizon_nonzero (n:ℕ){s:ℝ}(xi:ℝ)(hs:-1<s)(hS:s<1)(h0:s≠0)(j:ℕ):
    -(n:ℂ)+qB n xi+1-qC s+(j:ℂ)≠0:=by
  intro e;have h:=congrArg Complex.re e;simp [qB,qC] at h
  rcases lt_trichotomy j (2*n) with hj|hj|hj
  · have K:(j:ℝ)+1≤2*(n:ℝ):=by exact_mod_cast hj
    linarith
  · subst j;push_cast at h;apply h0;linarith
  · have K:2*(n:ℝ)+1≤(j:ℝ):=by exact_mod_cast hj
    linarith

theorem q_horizon_amplitude (n:ℕ){s:ℝ}(xi:ℝ)(hs:-1<s)(hS:s<1)(h0:s≠0):(qPoly n s xi).eval 1≠0:=
  modePoly_at_one_ne n _ _ (c_nonzero hs) (c_horizon_nonzero n xi hs hS h0)

theorem q_compact_solution (n:ℕ){s:ℝ}(xi:ℝ)(hs:-1<s){u:ℝ}(hu:u∈Ioo 0 1):
    compactKG (qnm n s xi) (thermalMass s) (angularSpec xi) (qField n s xi) u=0:=by
  have M:thermalMass s=thermalMass (-s):=by unfold thermalMass;ring
  have D:DifferentiableAt ℝ (deriv (radialPoly (qPoly n s xi))) u:=by rw[radialPoly_D];exact (radialPoly_deriv _ u).differentiableAt
  rw[M];unfold qField;rw[compact_gauss _ _ _ _ hu (fun v _=>(radialPoly_deriv _ v).differentiableAt) D]
  obtain ⟨A,B⟩:=q_arguments n s xi;rw[A,B,poly_ode];rw[show 1-((-s:ℝ):ℂ)=qC s by simp [qC]];rw[show polyGauss (-(n:ℂ)) (qB n xi) (qC s) (qPoly n s xi)=0 from modePoly_solves n _ _ (c_nonzero hs)];simp

theorem q_exterior_solution (n:ℕ){s:ℝ}(xi:ℝ)(hs:-1<s){r:ℝ}(hr:1<r):
    radialDiv (qnm n s xi) (thermalMass s) (angularSpec xi) (fun r=>qField n s xi (depth r)) r=0:=by
  have R(v:ℝ)(hv:v∈Ioo 0 1):DifferentiableAt ℝ (qField n s xi) v ∧ DifferentiableAt ℝ (deriv (qField n s xi)) v:=by
    apply weighted_regular _ _ _ (fun t _=>(radialPoly_deriv _ t).differentiableAt) hv;rw[radialPoly_D];exact (radialPoly_deriv _ v).differentiableAt
  rw[exterior_compact_KG _ _ _ (qField n s xi) (fun v hv=>(R v hv).1) hr (R _ (outside hr).2).2,q_compact_solution n xi hs (outside hr).2,mul_zero]

theorem q_spacetime_solution (n:ℕ){s:ℝ}(xi:ℝ)(hs:-1<s)(t:ℝ){r:ℝ}(hr:1<r):
    waveDiv (thermalMass s) (fun t r=>phase (qnm n s xi) t*qField n s xi (depth r))
      (fun t r=> -(angularSpec xi:ℂ)*(phase (qnm n s xi) t*qField n s xi (depth r))) t r=0:=by
  rw[separation,q_exterior_solution n xi hs hr,mul_zero]

def qSlowStrip (n:ℕ)(s xi:ℝ)(u:ℝ):ℂ:=posPower (horizonExp (qnm n s xi)) (1-u)*radialPoly (qPoly n s xi) u
lemma q_stripped (n:ℕ)(s xi u:ℝ):qField n s xi u/posPower (betaMinus (-s):ℂ) u=qSlowStrip n s xi u:=by
  unfold qField radialWeight qSlowStrip;field_simp[posPower_ne _ _]
lemma q_strip_zero (n:ℕ)(s xi:ℝ):qSlowStrip n s xi 0=1:=by simp[qSlowStrip,radialPoly,qPoly,modePoly_at_zero]
lemma q_strip_deriv (n:ℕ)(s xi:ℝ):DifferentiableAt ℝ (qSlowStrip n s xi) 0:=by
  have U:HasDerivAt (fun u:ℝ=>1-u) (-1) 0:=by convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id 0) using 1 <;> first|rfl|norm_num
  have P:HasDerivAt (posPower (horizonExp (qnm n s xi))) _ (1-(0:ℝ)):=posPower_deriv _ (by norm_num)
  exact (P.scomp 0 U).differentiableAt.mul (radialPoly_deriv _ 0).differentiableAt

/-- The selected Frobenius branch is pure through every fractional subleading
order 0≤d<1. In particular d=|s| removes any other quantization coefficient
also for the slow branch (where a leading-order limit alone would not suffice). -/
theorem q_pure_boundary (n:ℕ)(s xi:ℝ){d:ℝ}(hd:d<1):
    Tendsto (fun u:ℝ=>(qField n s xi u/posPower (betaMinus (-s):ℂ) u-1)/((u^d:ℝ):ℂ)) (𝓝[>]0) (𝓝 0):=by
  have H:=(q_strip_deriv n s xi).hasDerivAt.tendsto_slope_zero_right
  simp only[zero_add,q_strip_zero,Complex.real_smul,Complex.ofReal_inv] at H
  have C:ContinuousAt (fun u:ℝ=>((u^(1-d):ℝ):ℂ)) 0:=Complex.continuous_ofReal.continuousAt.comp (Real.continuous_rpow_const (by linarith)).continuousAt
  have T:Tendsto (fun u:ℝ=>((u^(1-d):ℝ):ℂ)) (𝓝[>]0) (𝓝 0):=by simpa only[Real.zero_rpow (show 1-d≠0 by linarith),Complex.ofReal_zero] using C.continuousWithinAt.tendsto (s:=Ioi 0)
  apply (show Tendsto _ (𝓝[>](0:ℝ)) (𝓝 (0:ℂ)) by simpa only[zero_mul] using T.mul H).congr'
  filter_upwards[self_mem_nhdsWithin] with u hu;have U:0<u:=hu
  rw[q_stripped,Real.rpow_sub U,Real.rpow_one,Complex.ofReal_div];field_simp[Complex.ofReal_ne_zero.mpr U.ne',Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos U d).ne']

/-- Nonzero finite field on the future horizon, evaluated in regular advanced
coordinates v rather than the singular static time t. -/
theorem q_EF_of_horizon_value (n:ℕ){s:ℝ}(xi v:ℝ)(H:(qPoly n s xi).eval 1≠0):
    ∃ C:ℂ,C≠0 ∧ Tendsto (fun r:ℝ=>phase (qnm n s xi) (v-tortoise r)*qField n s xi (depth r)) (𝓝[>]1) (𝓝 C):=by
  let ω:=qnm n s xi
  let q:ℂ:=betaMinus (-s)
  let A:ℝ→ℂ:=fun r=>phase ω v*posPower (I*ω) (r/(r+1))*posPower q (depth r)*radialPoly (qPoly n s xi) (depth r)
  have D:ContinuousAt depth 1:=by unfold depth;fun_prop (disch:=norm_num)
  have U:ContinuousAt (fun r:ℝ=>r/(r+1)) 1:=by fun_prop (disch:=norm_num)
  have C:ContinuousAt A 1:=by
    apply ContinuousAt.mul _ ((radialPoly_deriv _ (depth 1)).continuousAt.comp D)
    apply ContinuousAt.mul _ ((posPower_deriv q (show 0<depth 1 by norm_num[depth])).continuousAt.comp D)
    exact continuousAt_const.mul ((posPower_deriv (I*ω) (show 0<(1:ℝ)/(1+1) by norm_num)).continuousAt.comp (x:=1) (f:=fun r:ℝ=>r/(r+1)) U)
  refine ⟨A 1,?_,?_⟩
  · change phase ω v*posPower _ _*posPower _ _*radialPoly _ (depth 1)≠0
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (posPower_ne _ _)) (posPower_ne _ _))
    simpa [depth,radialPoly] using H
  · apply C.continuousWithinAt.tendsto.congr';filter_upwards[self_mem_nhdsWithin] with r hr
    change phase ω v*posPower (I*ω) (r/(r+1))*posPower q (depth r)*radialPoly (qPoly n s xi) (depth r)=phase ω (v-tortoise r)*qField n s xi (depth r)
    rw[←ingoing_EF ω v hr];unfold qField radialWeight horizonExp;ring

theorem q_EF_horizon (n:ℕ){s:ℝ}(xi v:ℝ)(hs:-1<s)(hS:s<1)(h0:s≠0):
    ∃ C:ℂ,C≠0 ∧ Tendsto (fun r:ℝ=>phase (qnm n s xi) (v-tortoise r)*qField n s xi (depth r)) (𝓝[>]1) (𝓝 C):= q_EF_of_horizon_value n xi v (q_horizon_amplitude n xi hs hS h0)

#print axioms q_spacetime_solution
#print axioms q_pure_boundary
#print axioms q_EF_horizon
end
end AdS4CFT3.Scalar.Thermal
