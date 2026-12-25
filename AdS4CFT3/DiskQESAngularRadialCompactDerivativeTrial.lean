import AdS4CFT3.DiskQESAngularGeneralRadialStateCurrent
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Actual radial weak tests with locally supported derivative and free axis height

A smooth radial bump q with support inside the
physical depth interval is the literal derivative of
a valid radial physical test surface, anchored at
the conformal rim by integration. The test becomes
constant beyond the bump, which is permitted by the
actual free axial height boundary. In particular
nonnegative local flux probes are available without
the spurious requirement ∫q=0 that would result
from compact support of the test height itself.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def radialCompactDerivativeGraph (q : ℝ→ℝ) (t _φ : ℝ):ℝ:=
  ∫x in 0..t,q x

theorem radial_compact_derivative_graph_radial {q : ℝ→ℝ} (C : Continuous q) (t φ : ℝ):
    graphRadial (radialCompactDerivativeGraph q) t φ=q t :=
  (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 0 t)
    C.measurable.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).deriv

theorem radial_compact_derivative_graph_angular (q : ℝ→ℝ) (t φ : ℝ):
    graphAngular (radialCompactDerivativeGraph q) t φ=0:=deriv_const _ _

theorem radial_compact_derivative_graph_periodic (q : ℝ→ℝ):
    CirclePeriodicGraph (radialCompactDerivativeGraph q):=fun _ _=>rfl

theorem radial_compact_derivative_graph_physical {q : ℝ→ℝ} (C : ContDiff ℝ 1 q)
    {a L : ℝ} (A : 0<a) (L0 : 0≤L)
    (B : ∀t,|q t|≤L) (S : ∀t≤a,q t=0):
    PhysicalFiniteGraph (radialCompactDerivativeGraph q) := by
  let h:=radialCompactDerivativeGraph q
  have D:∀t:ℝ,HasDerivAt (fun x=>∫y in 0..x,q y) (q t) t:=
    fun t=>intervalIntegral.integral_hasDerivAt_right (C.continuous.intervalIntegrable 0 t)
      C.continuous.measurable.stronglyMeasurable.stronglyMeasurableAtFilter C.continuous.continuousAt
  have R:measuredGraphR h=fun x=>q x.1 := funext fun x=>radial_compact_derivative_graph_radial C.continuous x.1 x.2
  have T:measuredGraphA h=fun _=>0:=funext fun x=>radial_compact_derivative_graph_angular q x.1 x.2
  have J:InteriorGraphJets h:=by
    constructor
    · intro t X φ
      exact (D t).differentiableAt
    · intro t X φ
      exact differentiableAt_const _
    · intro t X φ
      apply (C.differentiable (by norm_num) t).congr_of_eventuallyEq
      exact Eventually.of_forall fun x=>radial_compact_derivative_graph_radial C.continuous x φ
    · intro t X φ
      exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun x=>radial_compact_derivative_graph_angular q x φ)
    · intro t X φ
      exact (differentiableAt_const (c:=q t)).congr_of_eventuallyEq
        (Eventually.of_forall fun x=>radial_compact_derivative_graph_radial C.continuous t x)
    · intro t X φ
      exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun x=>radial_compact_derivative_graph_angular q t x)
  have M1:AEMeasurable (measuredGraphR h) diskMeasure:=by
    rw [R]
    exact (C.continuous.measurable.comp measurable_fst).aemeasurable
  have M2:AEMeasurable (measuredGraphA h) diskMeasure:=by rw [T];exact aemeasurable_const
  have MH:Measurable (measuredGraphHeight h):=
    (continuous_iff_continuousAt.mpr (fun t=>(D t).continuousAt)).measurable.comp measurable_fst
  have I:Integrable (fullQuad (measuredGraphR h) (measuredGraphA h)) diskMeasure:=by
    apply (integrable_const (L^2/a^2/2)).mono'
    · have W:AEMeasurable (fun x:ℝ×ℝ=>radialWeight x.1) diskMeasure:=(by unfold radialWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>radialWeight x.1)).aemeasurable
      have V:AEMeasurable (fun x:ℝ×ℝ=>angularWeight x.1) diskMeasure:=(by unfold angularWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>angularWeight x.1)).aemeasurable
      exact ((((W.mul (M1.pow_const (2:ℕ))).add (V.mul (M2.pow_const (2:ℕ)))).div_const 2)).aestronglyMeasurable
    · filter_upwards [ae_actual_depth] with x X
      have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
      have N:0≤fullQuad (measuredGraphR h) (measuredGraphA h) x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
      rw [Real.norm_of_nonneg N,R,T]
      unfold fullQuad quadratic
      simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
      by_cases Y:x.1≤a
      · rw [S x.1 Y,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div]
        positivity
      · have W:radialWeight x.1≤1/a^2:=by
          unfold radialWeight ang
          exact (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg x.1]) (sq_nonneg x.1)).trans
            (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos A) (pow_le_pow_left₀ A.le (le_of_not_ge Y) 2))
        have Q:(q x.1)^2≤L^2:=by
          have Z:|q x.1|^2≤L^2:=(sq_le_sq₀ (abs_nonneg _) L0).mpr (B x.1)
          rwa [sq_abs] at Z
        have K:=mul_le_mul W Q (sq_nonneg _) (by positivity : 0≤1/a^2)
        exact (div_le_div_of_nonneg_right K (by norm_num)).trans_eq (by ring)
  refine ⟨J,MH,M1,M2,I,L/a^3,div_nonneg L0 (pow_nonneg A.le _),?_⟩
  intro t X φ
  change |∫x in 0..t,q x|≤L/a^3*t^3
  by_cases Y:t≤a
  · have U:(∫x in 0..t,q x)=0:=by
      rw [intervalIntegral.integral_of_le X.1]
      calc
        _=∫_x in Ioc (0:ℝ) t,(0:ℝ):=by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x X0
          exact S x (X0.2.trans Y)
        _=0:=by simp
    rw [U,abs_zero]
    exact mul_nonneg (div_nonneg L0 (pow_nonneg A.le _)) (pow_nonneg X.1 _)
  · have U:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=L)
      (f:=q) (fun x _=>by simpa [Real.norm_eq_abs] using B x)
    rw [sub_zero,abs_of_nonneg X.1,Real.norm_eq_abs] at U
    have P:L*t≤L:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left X.2 L0
    have K:L≤L/a^3*t^3:=by
      have V:a^3≤t^3:=pow_le_pow_left₀ A.le (le_of_not_ge Y) 3
      have C0:0<a^3:=pow_pos A 3
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ C0).mpr (mul_le_mul_of_nonneg_left V L0)
    exact U.trans (P.trans K)

#print axioms radial_compact_derivative_graph_physical
end AdS4CFT3.DiskQES.Angular
