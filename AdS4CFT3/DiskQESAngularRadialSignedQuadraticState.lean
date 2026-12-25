import AdS4CFT3.DiskQESAngularRadialGeneralStatePhysicalEntropy
import AdS4CFT3.DiskQESAngularRadialQuadraticStateEntropy

/-!
# Actual QES stationarity for signed, possibly nonconvex state curvature
The exact small-source radial existence proof uses a
Lipschitz state response, not convexity.  Thus an
explicit signed local quadratic state entropy
S[z]=<F0,z>+λ‖z‖²/2 also yields an actual exact full
periodic weak stationary graph when
ε(‖F0‖₂+2|λ|)<1/2.  The sign restriction is necessary
for the earlier global minimum conclusion, not for
this actual stationary solution. No positivity or
convexity of arbitrary QFT entropy is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem radial_signed_quadratic_source_memLp {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|) (v : RadialClosedHeight):
    MemLp (radialQuadraticSource F0 l v) 2 RadialChartMeasure :=
  S.baseL2.add (radial_closed_height_extension_scaled_L2 v l)

theorem radial_signed_quadratic_source_norm_bound {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|) (v : RadialClosedHeight):
    radialAffineSourceNorm (radialQuadraticSource F0 l v)≤radialAffineSourceNorm F0+|l| *‖v‖ :=
  (radial_source_norm_triangle S.baseL2 (radial_closed_height_extension_scaled_L2 v l)).trans
    (add_le_add_right (radial_closed_height_extension_scaled_L2_bound v l) _)

theorem radial_signed_quadratic_source_difference_norm {F0 : ℝ→ℝ} (l : ℝ)
    (v w : RadialClosedHeight):
    radialAffineSourceNorm (radialQuadraticSource F0 l v-radialQuadraticSource F0 l w)≤|l| *‖v-w‖ := by
  have A:radialQuadraticSource F0 l v-radialQuadraticSource F0 l w=
      fun t=>l*radialClosedHeightExtension (v-w) t:=by
    funext t
    unfold radialQuadraticSource
    rw [radial_closed_height_extension_sub]
    simp only [Pi.sub_apply]
    ring
  rw [A]
  exact radial_closed_height_extension_scaled_L2_bound (v-w) l

theorem radial_signed_quadratic_response {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|):SmallRadialStateResponse eps |l| (radialQuadraticSource F0 l) := by
  refine ⟨S.epsPos,abs_nonneg _,radial_quadratic_feedback_contraction_factor S,
    fun v=>radial_signed_quadratic_source_memLp S v.1,
    fun v=>S.baseMeasurable.add ((continuous_const.mul (radial_closed_height_extension_continuous v.1)).measurable),
    fun v t T=>(S.baseContinuous t T).add ((continuous_const.mul
      (radial_closed_height_extension_continuous v.1)).continuousAt),?_,?_⟩
  · intro v
    have A:=radial_signed_quadratic_source_norm_bound S v.1
    have B:=mul_le_mul_of_nonneg_left v.2 (abs_nonneg l)
    have E:|l| *(2:ℝ)=2*|l|:=by ring
    rw [E] at B
    exact ((mul_le_mul_of_nonneg_left (A.trans (add_le_add_right B _)) S.epsPos.le).trans_lt S.small).le
  · intro v w
    exact radial_signed_quadratic_source_difference_norm l v.1 w.1

def radialSignedQuadraticStateEntropy {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|):DiskGradientL2→ℝ :=
  physicalLocalQuadraticStateEntropy (radialAffineDiskForce (radial_quadratic_feedback_base_affine S)) l

def radialSignedQuadraticStateForce {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|):DiskGradientL2→DiskGradientL2 :=
  physicalLocalQuadraticStateForce (radialAffineDiskForce (radial_quadratic_feedback_base_affine S)) l

theorem radial_signed_quadratic_actual_representative {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|):
    ActualRadialStateRepresentative (radial_signed_quadratic_response S) (radialSignedQuadraticStateForce S) := by
  intro v
  let T:=radial_general_feedback_affine_source (radial_signed_quadratic_response S) v
  let A:=radialAffineDiskForce (radial_quadratic_feedback_base_affine S)
  let z:=radialClosedHeightDiskL2 v.1
  change A+l • z=radialAffineDiskForce T
  apply Lp.ext
  filter_upwards [(radial_affine_disk_source_memLp (radial_quadratic_feedback_base_affine S)).coeFn_toLp,
    (radial_closed_height_disk_memLp v.1).coeFn_toLp,(radial_affine_disk_source_memLp T).coeFn_toLp,
    Lp.coeFn_add A (l • z),Lp.coeFn_smul l z] with x A0 B0 C0 D0 E0
  change (A+l • z) x=radialAffineDiskForce T x
  change A x=F0 x.1 at A0
  change z x=radialClosedHeightExtension v.1 x.1 at B0
  change radialAffineDiskForce T x=radialQuadraticSource F0 l v.1 x.1 at C0
  change (A+l • z) x=A x+(l • z) x at D0
  change (l • z) x=l*z x at E0
  rw [D0,A0,E0,B0,C0]
  rfl

theorem actual_radial_signed_quadratic_qes_stationary {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|):
    let T:=radial_signed_quadratic_response S
    ∃v:RadialHeightBall,
      let A:=radial_general_feedback_affine_source T v
      let H:=radial_affine_graph_physical A
      let Q:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
      let u:=radialAffineExactWeakQES A
      exactPeriodicQESResidual H Q u (radialSignedQuadraticStateForce S (periodicHeightOperator H Q u)) eps=0 ∧
      ∀w:periodicPhysicalClosure H Q,
        HasDerivAt (fun s:ℝ=>actualExactWeakGeneralizedEntropy H Q (radialSignedQuadraticStateEntropy S)
          (u+s • w) eps) 0 0 := by
  dsimp only
  let T:=radial_signed_quadratic_response S
  obtain ⟨v,V⟩:=actual_radial_general_feedback_fixedpoint T
  refine ⟨v,?_⟩
  let A:=radial_general_feedback_affine_source T v
  let H:=radial_affine_graph_physical A
  let Q:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
  let u:=radialAffineExactWeakQES A
  have U:=actual_radial_general_state_exact_residual T (radialSignedQuadraticStateForce S)
    (radial_signed_quadratic_actual_representative S) v V
  refine ⟨U,?_⟩
  exact (actual_exact_qes_residual_iff_stationarity H Q (radialSignedQuadraticStateEntropy S) u _
    (physical_local_quadratic_state_directional_force _ _ _) eps).mp U

#print axioms actual_radial_signed_quadratic_qes_stationary
end AdS4CFT3.DiskQES.Angular
