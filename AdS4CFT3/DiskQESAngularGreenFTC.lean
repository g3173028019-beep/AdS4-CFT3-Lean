import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Compact product-current Green identity

Actual differentiability and continuity of the two first
derivatives on a compact interval suffice to integrate the
true product-current derivative against a test. We isolate
this elementary FTC calculation independently of large
radial/angular graph definitions, so later exact identities
can instantiate it without expanding the physical Green
normalizations in their proofs.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskQES.Angular

theorem compact_product_green_FTC {r s : ℝ} (RS : r≤s) {u v du dv : ℝ→ℝ}
    (U : ∀t∈Icc r s,HasDerivAt u (du t) t) (V : ∀t∈Icc r s,HasDerivAt v (dv t) t)
    (DU : ContinuousOn du (Icc r s)) (DV : ContinuousOn dv (Icc r s)):
    (∫t in r..s,du t*v t+u t*dv t)=u s*v s-u r*v r := by
  have UC:ContinuousOn u (Icc r s):=fun t T=>(U t T).continuousAt.continuousWithinAt
  have VC:ContinuousOn v (Icc r s):=fun t T=>(V t T).continuousAt.continuousWithinAt
  have C:ContinuousOn (fun t=>du t*v t+u t*dv t) (Icc r s):=(DU.mul VC).add (UC.mul DV)
  have E:∀t∈uIcc r s,HasDerivAt (fun t=>u t*v t) (du t*v t+u t*dv t) t:=by
    intro t T;rw [uIcc_of_le RS] at T
    exact (U t T).fun_mul (V t T)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt E
  exact C.intervalIntegrable_of_Icc RS

#print axioms compact_product_green_FTC
end AdS4CFT3.DiskQES.Angular
