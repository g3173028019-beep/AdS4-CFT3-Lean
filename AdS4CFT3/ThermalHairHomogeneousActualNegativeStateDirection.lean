import AdS4CFT3.ThermalHairHomogeneousActualNonlinearStateLocalMinimum
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # A negative physical thermodynamic Hessian direction gives genuine descent

The actual Legendre-adjusted energy restricted to a state ray
has derivative given by the ordinary physical gradient law.
A negative Hessian quadratic direction makes that derivative
strictly negative on every sufficiently short positive ray.
This proves a true nonlinear thermodynamic descending direction,
not merely a formal quadratic signature or a dynamical instability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

theorem state_pairing_comm (a b:ℝ×ℝ):statePairing a b=statePairing b a:=by
  unfold statePairing;ring

theorem actual_negative_hessian_direction_energy_descent
    {E:(ℝ×ℝ)→ℝ} {F:(ℝ×ℝ)→(ℝ×ℝ)} {x v:ℝ×ℝ} {H:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)}
    (D:HasFDerivAt F H x) (neg:statePairing (H v) v<0)
    (Law:∀ᶠ y in 𝓝 x,HasFDerivAt E (statePairCovector (F y)) y):
    ∀ᶠ s in 𝓝[>](0:ℝ),E (x+s • v)-s*statePairing (F x) v<E x:=by
  let line:=fun s:ℝ=>x+s • v
  let q:=fun s:ℝ=>statePairing (F (line s)-F x) v
  let f:=fun s:ℝ=>E (line s)-s*statePairing (F x) v
  have lineD(s:ℝ):HasDerivAt line v s:=by
    have K:HasDerivAt (fun r:ℝ=>x+r • v) _ s:=(hasDerivAt_const s x).fun_add ((hasDerivAt_id' s).smul_const v)
    exact K.congr_deriv (by simp)
  have line0:line 0=x:=by simp [line]
  have d0:HasFDerivAt F H (line 0):=by rwa [line0]
  have K:HasDerivAt (fun s=>F (line s)-F x) (H v) 0:=by
    simpa only [Function.comp_def,sub_zero] using (d0.comp_hasDerivAt 0 (lineD 0)).sub_const (F x)
  have Q:HasDerivAt q (statePairing (H v) v) 0:=by
    have h:HasDerivAt (fun s=>statePairCovector v (F (line s)-F x)) (statePairCovector v (H v)) 0:=
      (statePairCovector v).hasFDerivAt.comp_hasDerivAt 0 K
    simpa only [state_pair_covector_apply,state_pairing_comm v] using h
  have q0:q 0=0:=by simp [q,line0,statePairing]
  have sneg:∀ᶠ s in 𝓝 (0:ℝ),0<s→q s<0:=by
    have S:=eventually_nhdsWithin_sign_eq_of_deriv_neg (show deriv q 0<0 by rw [Q.deriv];exact neg) q0
    filter_upwards [S] with s hs
    intro sp
    rw [zero_sub,sign_neg (neg_lt_zero.mpr sp)] at hs
    exact sign_eq_neg_one_iff.mp hs
  have lt:Tendsto line (𝓝 (0:ℝ)) (𝓝 x):=by
    rw [←line0]
    exact (lineD 0).continuousAt.tendsto
  have LJ:∀ᶠ s in 𝓝 (0:ℝ),HasDerivAt f (q s) s:=by
    filter_upwards [lt.eventually Law] with s ed
    have E1:=ed.comp_hasDerivAt s (lineD s)
    have E2:HasDerivAt (fun r:ℝ=>r*statePairing (F x) v) (statePairing (F x) v) s:=by
      simpa using (hasDerivAt_id' s).mul_const (statePairing (F x) v)
    have H1:=E1.fun_sub E2
    simpa only [f,q,state_pair_covector_apply,state_pairing_sub_left,Function.comp_def] using H1
  obtain ⟨ε,ep,hε⟩:=Metric.eventually_nhds_iff.mp (LJ.and sneg)
  filter_upwards [Ioo_mem_nhdsGT ep] with s hs
  have within(r:ℝ)(hr:r∈Icc (0:ℝ) s):dist r 0<ε:=by
    rw [dist_zero_right,Real.norm_of_nonneg hr.1]
    exact hr.2.trans_lt hs.2
  have anti:StrictAntiOn f (Icc 0 s):=by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 s)
      (fun r hr=>(hε (within r hr)).1.continuousAt.continuousWithinAt)
    intro r hr
    rw [interior_Icc] at hr
    have H:=hε (within r ⟨hr.1.le,hr.2.le⟩)
    rw [H.1.deriv]
    exact H.2 hr.1
  have e:=anti (show (0:ℝ)∈Icc 0 s from ⟨le_rfl,hs.1.le⟩) (show s∈Icc 0 s from ⟨hs.1.le,le_rfl⟩) hs.1
  simpa [f,line,line0] using e

#print axioms actual_negative_hessian_direction_energy_descent
end AdS4CFT3.Scalar.Thermal.Homogeneous
