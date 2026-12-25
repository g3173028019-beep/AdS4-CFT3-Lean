import AdS4CFT3.DiskQESAngularRadialQuadraticFeedback

/-!
# Actual small radial source-map existence with nonlocal state feedback
The nonlinear area response estimate does not require a
local state Hessian.  An explicitly supplied possibly
nonlocal radial force map on the compact physical height
chart is allowed, provided its actual L² difference is
Lipschitz, it maps the uniform height ball into the
subcritical source ball, and 4εK<1.  Banach gives a true
self-consistent nonperturbative radial height, regardless
of any global H¹ coercivity.  The full measured disk state
interface and weak entropy variational consequences
require a separate supplied directional-force identity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

structure SmallRadialStateResponse (eps K : ℝ) (F : RadialClosedHeight→ℝ→ℝ) : Prop where
  epsPos : 0<eps
  lipNonneg : 0≤K
  contraction : 4*eps*K<1
  sourceL2 : ∀v:RadialHeightBall,MemLp (F v.1) 2 RadialChartMeasure
  sourceMeasurable : ∀v:RadialHeightBall,Measurable (F v.1)
  sourceContinuous : ∀v:RadialHeightBall,∀t∈Ioo (0:ℝ) 1,ContinuousAt (F v.1) t
  halfSmall : ∀v:RadialHeightBall,eps*radialAffineSourceNorm (F v.1)≤1/2
  sourceLipschitz : ∀v w:RadialHeightBall,radialAffineSourceNorm (F v.1-F w.1)≤K*‖v.1-w.1‖

theorem radial_general_feedback_affine_source {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (v : RadialHeightBall):
    SmallRadialAffineState eps (F v.1) :=
  ⟨S.sourceL2 v,S.sourceMeasurable v,S.sourceContinuous v,S.epsPos.le,
    (S.halfSmall v).trans_lt (by norm_num)⟩

def radialGeneralResponse {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (v : RadialHeightBall):RadialClosedHeight :=
  ⟨fun t=>radialAffinePrimitive eps (F v.1) t,
    (radial_affine_primitive_continuous (radial_general_feedback_affine_source S v)).comp continuous_subtype_val⟩

theorem radial_general_response_in_ball {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (v : RadialHeightBall):
    ‖radialGeneralResponse S v‖≤2 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro t
  change ‖radialAffinePrimitive eps (F v.1) t‖≤2
  rw [Real.norm_eq_abs]
  have H:=radial_general_feedback_affine_source S v
  have A:=radial_affine_primitive_uniform_bound H t.2
  have B:=actual_half_source_slope_energy_scale_le_one H (S.halfSmall v)
  linarith only [A,B]

def radialGeneralFeedback {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (v : RadialHeightBall):RadialHeightBall :=
  ⟨radialGeneralResponse S v,radial_general_response_in_ball S v⟩

theorem radial_general_response_lipschitz {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (v w : RadialHeightBall):
    ‖radialGeneralResponse S v-radialGeneralResponse S w‖≤4*eps*K*‖v.1-w.1‖ := by
  have E:=S.epsPos.le
  have L:=S.lipNonneg
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖radialAffinePrimitive eps (F v.1) t-radialAffinePrimitive eps (F w.1) t‖≤_
  rw [Real.norm_eq_abs]
  have A:=actual_radial_affine_primitive_sup_lipschitz (radial_general_feedback_affine_source S v)
    (radial_general_feedback_affine_source S w) (S.halfSmall v) (S.halfSmall w) t.2
  exact A.trans ((mul_le_mul_of_nonneg_left (S.sourceLipschitz v w) (by positivity : 0≤4*eps)).trans_eq (by ring))

theorem radial_general_feedback_contracting {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F):
    ContractingWith ⟨4*eps*K,mul_nonneg (mul_nonneg (by norm_num) S.epsPos.le) S.lipNonneg⟩
      (radialGeneralFeedback S) := by
  refine ⟨S.contraction,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (radialGeneralResponse S x) (radialGeneralResponse S y)≤4*eps*K*dist x.1 y.1
  simpa only [dist_eq_norm] using radial_general_response_lipschitz S x y

theorem actual_radial_general_feedback_fixedpoint {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F):
    ∃v:RadialHeightBall,∀t∈Icc (0:ℝ) 1,
      radialAffinePrimitive eps (F v.1) t=radialClosedHeightExtension v.1 t := by
  letI:=radial_height_ball_complete
  obtain ⟨v,V,_⟩:=(radial_general_feedback_contracting S).exists_fixedPoint (⟨0,by simp⟩:RadialHeightBall)
    (edist_ne_top _ _)
  refine ⟨v,?_⟩
  intro t T
  rw [radial_closed_height_extension_eq v.1 T]
  have E:radialGeneralResponse S v=v.1:=congrArg Subtype.val V
  exact congrArg (fun f:RadialClosedHeight=>f ⟨t,T⟩) E

theorem radial_quadratic_source_is_small_radial_response {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l):SmallRadialStateResponse eps l (radialQuadraticSource F0 l) :=
  ⟨S.epsPos,S.lambdaNonneg,radial_quadratic_feedback_contraction_factor S,
    fun v=>radial_quadratic_source_memLp S v.1,
    fun v=>(radial_quadratic_feedback_affine_source S v).sourceMeasurable,
    fun v=>(radial_quadratic_feedback_affine_source S v).sourceContinuous,
    fun v=>(radial_quadratic_source_half_small S v).le,
    fun v w=>radial_quadratic_source_difference_norm S v.1 w.1⟩

#print axioms actual_radial_general_feedback_fixedpoint
#print axioms radial_quadratic_source_is_small_radial_response
end AdS4CFT3.DiskQES.Angular
