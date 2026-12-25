import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Constructing the optical radial primitive on the real exterior

The tortoise coordinate need not be supplied as separate input to the
black hole problem. On the actual exterior the speed is positive and
continuous, so the integral of its reciprocal from any fixed exterior
radius is differentiable with the required derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set MeasureTheory
open scoped Interval

def opticalClockPrimitive (R:ℝ) (s:ℝ→ℝ) (r:ℝ):ℝ:=
  ∫ x in R+1..r, 1/s x

theorem opticalClockPrimitive_derivative {R:ℝ} {s:ℝ→ℝ}
    (S:∀r>R,ContinuousAt s r) (sp:∀r>R,0<s r)
    {r:ℝ} (hr:R<r):
    HasDerivAt (opticalClockPrimitive R s) (1/s r) r:=by
  have H:∀x∈Ioi R,ContinuousAt (fun t=>1/s t) x:=by
    intro x hx
    exact continuousAt_const.div (S x hx) (sp x hx).ne'
  have M:StronglyMeasurableAtFilter (fun t=>1/s t) (nhds r):=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi H r hr
  have C:ContinuousOn (fun t=>1/s t) (uIcc (R+1) r):=by
    apply (continuousOn_of_forall_continuousAt H).mono
    rw [uIcc]
    intro x hx
    exact (lt_min (lt_add_one R) hr).trans_le hx.1
  exact intervalIntegral.integral_hasDerivAt_right C.intervalIntegrable M (H r hr)

#print axioms opticalClockPrimitive_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
