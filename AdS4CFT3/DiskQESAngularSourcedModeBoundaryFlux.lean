import AdS4CFT3.DiskQESAngularMixedResponseDispatch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Actual shifted Jacobi flux reciprocity for the normalizable coefficient

For an actual sourced QES mode u with J=p u′−A and
J′=q²wu+qB, and an actual homogeneous boundary-source
response v, the literal Wronskian
    W=v(pu′−A)−u p v′
satisfies W′=q v B−v′ A; the q² term and ordinary
cross derivatives cancel exactly. Thus the normalizable
coefficient is determined by an actual physical Green
boundary-work identity, not by a separate arbitrary
normalizable data assignment. This module proves the
compact exact identity, leaving the physical endpoint
passage to the established trace and energy estimates.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

def physicalShiftedModalWronskian (u v A : ℝ→ℝ) (t : ℝ) : ℝ :=
  v t*(radialWeight t*deriv u t-A t)-u t*(radialWeight t*deriv v t)

theorem actual_shifted_modal_wronskian_derivative {q : ℕ} {u v A B : ℝ→ℝ}
    (U : radialC2 u) (V : MixedModeResponse q (fun _=>0) v)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv u x-A x)
      ((q:ℝ)^2*angularWeight t*u t+(q:ℝ)*B t) t)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (physicalShiftedModalWronskian u v A)
      ((q:ℝ)*v t*B t-deriv v t*A t) t := by
  have Du:= (U t T).1.hasDerivAt
  have Dv:= (V.jets t T).1.hasDerivAt
  have F:=V.equation t T
  have E:HasDerivAt (fun x=>radialWeight x*deriv v x) ((q:ℝ)^2*angularWeight t*v t) t:=by simpa using F
  unfold physicalShiftedModalWronskian
  apply ((Dv.fun_mul (D t T)).fun_sub (Du.fun_mul E)).congr_deriv
  ring

theorem actual_shifted_modal_wronskian_compact_work {q : ℕ} {u v A B : ℝ→ℝ}
    (U : radialC2 u) (V : MixedModeResponse q (fun _=>0) v)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv u x-A x)
      ((q:ℝ)^2*angularWeight t*u t+(q:ℝ)*B t) t)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1)
    (AI : ContinuousOn A (Icc r s)) (BI : ContinuousOn B (Icc r s)):
    (∫t in r..s,(q:ℝ)*v t*B t-deriv v t*A t)=
      physicalShiftedModalWronskian u v A s-physicalShiftedModalWronskian u v A r := by
  have Z:∀t∈Icc r s,t∈Ioo (0:ℝ) 1:=fun t T=>⟨R.trans_le T.1,T.2.trans_lt S⟩
  have VC:ContinuousOn v (Icc r s):=fun t T=>(V.jets t (Z t T)).1.continuousAt.continuousWithinAt
  have VD:ContinuousOn (deriv v) (Icc r s):=fun t T=>(V.jets t (Z t T)).2.continuousAt.continuousWithinAt
  have C:ContinuousOn (fun t=>(q:ℝ)*v t*B t-deriv v t*A t) (Icc r s):=
    ((continuousOn_const.mul VC).mul BI).sub (VD.mul AI)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t T
    rw [uIcc_of_le RS.le] at T
    exact actual_shifted_modal_wronskian_derivative U V D (Z t T)
  · exact C.intervalIntegrable_of_Icc RS.le

#print axioms actual_shifted_modal_wronskian_compact_work
end AdS4CFT3.DiskQES.Angular
