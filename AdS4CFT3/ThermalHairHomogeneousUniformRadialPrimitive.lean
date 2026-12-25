import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! # A local uniform radial profile primitive for first-order parameter families

The nonlinear static boundary-value problem is naturally solved
in Banach spaces of radial profiles. Differentiability in the
parameter of a continuous radial-derivative profile is enough
to commute one spatial derivative and a parameter variation;
joint twice differentiability in spacetime and parameter is
unnecessary. Here the primitive is a bounded operator for any
real Banach-valued profile; integration is confined to a fixed
nonsingular local radial window.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory
open scoped Topology Interval

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def uniformRadialClamp {l h:ℝ} (L:l≤h) (x:ℝ):Icc l h:=
  ⟨max l (min h x),le_max_left _ _,max_le L (min_le_left _ _)⟩

theorem uniformRadialClamp_continuous {l h:ℝ} (L:l≤h):
    Continuous (uniformRadialClamp L):=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem uniformRadialClamp_interior {l h:ℝ} (L:l≤h) {x:ℝ} (X:x∈Icc l h):
    (uniformRadialClamp L x:ℝ)=x:=by
  change max l (min h x)=x
  rw [min_eq_right X.2,max_eq_right X.1]

def uniformRadialReadout {l h:ℝ} (L:l≤h) (Q:C(Icc l h,E)) (x:ℝ):E:=
  Q (uniformRadialClamp L x)

theorem uniformRadialReadout_continuous {l h:ℝ} (L:l≤h) (Q:C(Icc l h,E)):
    Continuous (uniformRadialReadout L Q):=
  Q.continuous.comp (uniformRadialClamp_continuous L)

def uniformRadialPrimitiveCLM {l h:ℝ} (L:l≤h) (a b:ℝ):C(Icc l h,E)→L[ℝ] E:=
  LinearMap.mkContinuous
    { toFun:=fun Q=>∫ x in a..b,uniformRadialReadout L Q x
      map_add':=fun Q V=>by
        change (∫ x in a..b,uniformRadialReadout L Q x+uniformRadialReadout L V x)=_
        exact intervalIntegral.integral_add ((uniformRadialReadout_continuous L Q).intervalIntegrable _ _)
          ((uniformRadialReadout_continuous L V).intervalIntegrable _ _)
      map_smul':=fun c Q=>by
        change (∫ x in a..b,c • uniformRadialReadout L Q x)=_
        exact intervalIntegral.integral_smul c _ }
    |b-a| (fun Q=>by
      change ‖∫ x in a..b,uniformRadialReadout L Q x‖≤ |b-a| * ‖Q‖
      rw [mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x _=>Q.norm_coe_le_norm _))

theorem uniformRadialPrimitive_apply {l h:ℝ} (L:l≤h) (a b:ℝ) (Q:C(Icc l h,E)):
    uniformRadialPrimitiveCLM L a b Q=∫ x in a..b,uniformRadialReadout L Q x:=rfl

theorem uniformRadialPrimitive_radial_jet {l h:ℝ} (L:l≤h) (a u:ℝ) (Q:C(Icc l h,E)):
    HasDerivAt (fun b=>uniformRadialPrimitiveCLM L a b Q) (uniformRadialReadout L Q u) u:=by
  have H:=uniformRadialReadout_continuous L Q
  exact intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable _ _)
    H.aestronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt

theorem uniformRadialPrimitive_parameter_jet {l h:ℝ} (L:l≤h) (a b:ℝ)
    {Q:ℝ→C(Icc l h,E)} {Q1:C(Icc l h,E)} {t:ℝ}
    (H:HasDerivAt Q Q1 t):
    HasDerivAt (fun s=>uniformRadialPrimitiveCLM L a b (Q s))
      (uniformRadialPrimitiveCLM L a b Q1) t:=
  by simpa only [Function.comp_def] using (uniformRadialPrimitiveCLM (E:=E) L a b).hasFDerivAt.comp_hasDerivAt t H

#print axioms uniformRadialPrimitive_parameter_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
