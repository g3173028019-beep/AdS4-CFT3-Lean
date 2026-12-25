import AdS4CFT3.DiskQESAngularRadialFeedbackSourceNorm
import AdS4CFT3.DiskQESAngularRadialAffineResponseLipschitz
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A self-consistent exact nonlinear radial state feedback
For the explicitly prescribed physical state entropy
S[z]=<F0,z>+λ‖z‖²/2 with λ≥0, the nonlinear radial
area solution map is a contraction on the closed uniform
height ball ‖v‖∞≤2 whenever
ε(‖F0‖₂+2λ)<1/2. Every intermediate source is the
actual state force evaluated at its input height, with
a uniform nonlinear current gap. The complete-space
fixed point has no reliance on area coercivity in H¹.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

structure SmallRadialQuadraticState (eps : ℝ) (F0 : ℝ→ℝ) (l : ℝ) : Prop where
  baseL2 : MemLp F0 2 RadialChartMeasure
  baseMeasurable : Measurable F0
  baseContinuous : ∀t∈Ioo (0:ℝ) 1,ContinuousAt F0 t
  epsPos : 0<eps
  lambdaNonneg : 0≤l
  small : eps*(radialAffineSourceNorm F0+2*l)<1/2

def radialQuadraticSource (F0 : ℝ→ℝ) (l : ℝ) (v : RadialClosedHeight) (t : ℝ):ℝ :=
  F0 t+l*radialClosedHeightExtension v t

theorem radial_quadratic_source_memLp {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialClosedHeight):
    MemLp (radialQuadraticSource F0 l v) 2 RadialChartMeasure :=
  S.baseL2.add (radial_closed_height_extension_scaled_L2 v l)

theorem radial_quadratic_source_norm_bound {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialClosedHeight):
    radialAffineSourceNorm (radialQuadraticSource F0 l v)≤radialAffineSourceNorm F0+l*‖v‖ := by
  have A:=radial_source_norm_triangle S.baseL2 (radial_closed_height_extension_scaled_L2 v l)
  have B:=radial_closed_height_extension_scaled_L2_bound v l
  rw [abs_of_nonneg S.lambdaNonneg] at B
  exact A.trans (add_le_add_right B _)

theorem radial_quadratic_source_difference_norm {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v w : RadialClosedHeight):
    radialAffineSourceNorm (radialQuadraticSource F0 l v-radialQuadraticSource F0 l w)≤l*‖v-w‖ := by
  have A:radialQuadraticSource F0 l v-radialQuadraticSource F0 l w=
      fun t=>l*radialClosedHeightExtension (v-w) t:=by
    funext t
    unfold radialQuadraticSource
    rw [radial_closed_height_extension_sub]
    simp only [Pi.sub_apply]
    ring
  rw [A]
  simpa only [abs_of_nonneg S.lambdaNonneg] using radial_closed_height_extension_scaled_L2_bound (v-w) l

abbrev RadialHeightBall := {v:RadialClosedHeight // ‖v‖≤2}

theorem radial_quadratic_source_half_small {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall):
    eps*radialAffineSourceNorm (radialQuadraticSource F0 l v.1)<1/2 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((radial_quadratic_source_norm_bound S v.1).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left v.2 S.lambdaNonneg) _)) S.epsPos.le) 
  simpa only [mul_comm l 2] using S.small

theorem radial_quadratic_feedback_affine_source {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall):
    SmallRadialAffineState eps (radialQuadraticSource F0 l v.1) :=
  ⟨radial_quadratic_source_memLp S v.1,
    S.baseMeasurable.add ((continuous_const.mul (radial_closed_height_extension_continuous v.1)).measurable),
    fun t T=>(S.baseContinuous t T).add
      ((continuous_const.mul (radial_closed_height_extension_continuous v.1)).continuousAt),
    S.epsPos.le,(radial_quadratic_source_half_small S v).trans (by norm_num)⟩

theorem radial_quadratic_feedback_base_affine {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l):SmallRadialAffineState eps F0 :=
  ⟨S.baseL2,S.baseMeasurable,S.baseContinuous,S.epsPos.le,
    (mul_le_mul_of_nonneg_left (by linarith only [S.lambdaNonneg]:
        radialAffineSourceNorm F0≤radialAffineSourceNorm F0+2*l) S.epsPos.le).trans_lt
      (S.small.trans (by norm_num))⟩

def radialQuadraticResponse {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall):RadialClosedHeight :=
  ⟨fun t=>radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t,
    (radial_affine_primitive_continuous (radial_quadratic_feedback_affine_source S v)).comp continuous_subtype_val⟩

theorem actual_half_source_slope_energy_scale_le_one {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) (A : eps*radialAffineSourceNorm F≤1/2):
    radialAffineSlopeEnergyScale eps F≤1 := by
  let a:=eps*radialAffineSourceNorm F
  have N:0≤a:=mul_nonneg S.epsNonneg (radial_affine_source_norm_nonneg F)
  have P:0<radialAffineSmallSourceGap eps F:=small_radial_affine_gap_pos S
  have G:(1/2:ℝ)≤sqrt (radialAffineSmallSourceGap eps F):=by
    rw [←sqrt_sq (by norm_num : 0≤(1/2:ℝ))]
    apply sqrt_le_sqrt
    unfold radialAffineSmallSourceGap
    have Q:=mul_le_mul_of_nonneg_left (show a≤1/2 from A) N
    change (1/2:ℝ)^2≤1-a^2
    have A0:a≤1/2:=A
    nlinarith only [A0,Q]
  unfold radialAffineSlopeEnergyScale
  apply (div_le_iff₀ (sqrt_pos.mpr P)).mpr
  rw [one_mul]
  exact A.trans G

theorem radial_quadratic_response_in_ball {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall):
    ‖radialQuadraticResponse S v‖≤2 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro t
  change ‖radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t‖≤2
  rw [Real.norm_eq_abs]
  have H:=radial_quadratic_feedback_affine_source S v
  have L:=radial_affine_primitive_uniform_bound H t.2
  have M:=actual_half_source_slope_energy_scale_le_one H (radial_quadratic_source_half_small S v).le
  linarith only [L,M]

def radialQuadraticFeedback {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall):RadialHeightBall :=
  ⟨radialQuadraticResponse S v,radial_quadratic_response_in_ball S v⟩

theorem radial_quadratic_feedback_contraction_factor {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l):4*eps*l<1 := by
  have N:=mul_nonneg S.epsPos.le (radial_affine_source_norm_nonneg F0)
  nlinarith only [S.small,N]

theorem radial_quadratic_response_lipschitz {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v w : RadialHeightBall):
    ‖radialQuadraticResponse S v-radialQuadraticResponse S w‖≤4*eps*l*‖v.1-w.1‖ := by
  have E0:=S.epsPos.le
  have L0:=S.lambdaNonneg
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t-
    radialAffinePrimitive eps (radialQuadraticSource F0 l w.1) t‖≤_
  rw [Real.norm_eq_abs]
  have A:=actual_radial_affine_primitive_sup_lipschitz
    (radial_quadratic_feedback_affine_source S v) (radial_quadratic_feedback_affine_source S w)
    (radial_quadratic_source_half_small S v).le (radial_quadratic_source_half_small S w).le t.2
  exact A.trans ((mul_le_mul_of_nonneg_left (radial_quadratic_source_difference_norm S v.1 w.1)
    (by positivity : 0≤4*eps)).trans_eq (by ring))

theorem radial_quadratic_feedback_contracting {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l):
    ContractingWith ⟨4*eps*l,mul_nonneg (mul_nonneg (by norm_num) S.epsPos.le) S.lambdaNonneg⟩ (radialQuadraticFeedback S) := by
  refine ⟨radial_quadratic_feedback_contraction_factor S,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (radialQuadraticResponse S x) (radialQuadraticResponse S y)≤(4*eps*l)*dist x.1 y.1
  simpa only [dist_eq_norm] using radial_quadratic_response_lipschitz S x y

theorem radial_height_ball_complete : CompleteSpace RadialHeightBall := by
  have C:IsClosed {v:RadialClosedHeight | ‖v‖≤2}:=isClosed_le continuous_norm continuous_const
  exact C.isComplete.completeSpace_coe

theorem actual_radial_quadratic_feedback_fixedpoint {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l):
    ∃v:RadialHeightBall,∀t∈Icc (0:ℝ) 1,
      radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t=radialClosedHeightExtension v.1 t := by
  letI:=radial_height_ball_complete
  let v0:RadialHeightBall:=⟨0,by simp⟩
  obtain ⟨v,V,_⟩:=(radial_quadratic_feedback_contracting S).exists_fixedPoint v0 (edist_ne_top _ _)
  refine ⟨v,?_⟩
  intro t T
  rw [radial_closed_height_extension_eq v.1 T]
  have E:radialQuadraticResponse S v=v.1:=congrArg Subtype.val V
  exact congrArg (fun f:RadialClosedHeight=>f ⟨t,T⟩) E

#print axioms radial_quadratic_response_lipschitz
#print axioms actual_radial_quadratic_feedback_fixedpoint
end AdS4CFT3.DiskQES.Angular
