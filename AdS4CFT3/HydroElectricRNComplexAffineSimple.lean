import AdS4CFT3.HydroElectricRNComplexAffineZero
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Meromorphic.Order
/-!
# Uniform simple affine zeros give genuine simple poles
Complex differentiability on a larger disk and compact
uniform convergence imply uniform derivative convergence
on the smaller disk. A derivative within 1/2 of unity is
nonzero and additionally yields injectivity by the convex
mean-value inequality applied to f−id. Thus the local
affine-limit root is unique and simple. The meromorphic
order is exactly −1 for any analytic nonvanishing numerator.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

lemma near_affine_derivative_inj {f:ℂ→ℂ} {c:ℂ} {r:ℝ}
    (A:∀z∈ball c r,DifferentiableAt ℂ f z)
    (B:∀z∈ball c r,‖deriv f z-1‖≤1/2):
    InjOn f (ball c r):=by
  intro x X y Y E
  let g:=fun z=>f z-z
  have G:∀z∈ball c r,DifferentiableAt ℂ g z:=fun z Z=>(A z Z).sub differentiableAt_id
  have H:∀z∈ball c r,‖deriv g z‖≤1/2:=by
    intro z Z
    have T:HasDerivAt g (deriv f z-1) z:=(A z Z).hasDerivAt.sub (hasDerivAt_id z)
    rw [T.deriv]
    exact B z Z
  have V:=Convex.norm_image_sub_le_of_norm_deriv_le G H (convex_ball c r) X Y
  dsimp [g] at V
  rw [E] at V
  have E0:f y-y-(f y-x)=x-y:=by ring
  rw [E0,norm_sub_rev] at V
  have W:‖y-x‖=0:=by linarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp W)).symm

lemma near_affine_derivative_nonzero {f:ℂ→ℂ} {z:ℂ}
    (B:‖deriv f z-1‖≤1/2):deriv f z≠0:=by
  intro E
  rw [E,zero_sub,norm_neg,norm_one] at B
  norm_num at B

theorem complex_affine_simple_root_eventually {ι:Type*} {l:Filter ι}
    {F:ι→ℂ→ℂ} {c:ℂ} {r R:ℝ} (hr:0<r) (hR:r<R)
    (A:∀ᶠ i in l,∀z∈closedBall c R,AnalyticAt ℂ (F i) z)
    (U:TendstoUniformlyOn F (fun z=>z-c) l (closedBall c R)):
    ∀ᶠ i in l,∃z∈ball c r,F i z=0∧deriv (F i) z≠0∧
      ∀w∈ball c r,F i w=0→w=z:=by
  have D:∀ᶠ i in l,DifferentiableOn ℂ (F i) (ball c R):=by
    filter_upwards [A] with i Ai
    exact fun z Z=>(Ai z (ball_subset_closedBall Z)).differentiableAt.differentiableWithinAt
  have CL:closedBall c r⊆ball c R:=closedBall_subset_ball hR
  have UD:TendstoLocallyUniformlyOn (deriv ∘ F) (deriv (fun z:ℂ=>z-c)) l (ball c R):=
    (U.tendstoLocallyUniformlyOn.mono ball_subset_closedBall).deriv D isOpen_ball
  have DU:= (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall c r)).mp (UD.mono CL)
  have DE:deriv (fun z:ℂ=>z-c)=(fun _=>1):=by
    funext z
    exact ((hasDerivAt_id z).sub_const c).deriv
  rw [DE] at DU
  rw [Metric.tendstoUniformlyOn_iff] at DU
  have S:∀ᶠ i in l,DiffContOnCl ℂ (F i) (ball c r):=by
    filter_upwards [A] with i Ai
    have C:closure (ball c r)⊆closedBall c R:=by
      rw [closure_ball c hr.ne']
      exact closedBall_subset_closedBall hR.le
    exact ⟨fun z Z=>(Ai z (C (subset_closure Z))).differentiableAt.differentiableWithinAt,
      fun z Z=>(Ai z (C Z)).continuousAt.continuousWithinAt⟩
  have E:=complex_zero_eventually_of_uniform_affine hr S
    (U.mono (closedBall_subset_closedBall hR.le))
  filter_upwards [E,A,DU (1/2) (by norm_num)] with i Ei Ai Bi
  obtain ⟨z,Z,Fz⟩:=Ei
  have B:∀w∈ball c r,‖deriv (F i) w-1‖≤1/2:=by
    intro w W
    have V:=Bi w (ball_subset_closedBall W)
    rw [dist_comm,dist_eq_norm] at V
    exact V.le
  have I:=near_affine_derivative_inj
    (fun w W=>(Ai w (closedBall_subset_closedBall hR.le (ball_subset_closedBall W))).differentiableAt) B
  exact ⟨z,Z,Fz,near_affine_derivative_nonzero (B z Z),
    fun w W Fw=>I W Z (Fw.trans Fz.symm)⟩

theorem analytic_simple_zero_quotient_pole {U C:ℂ→ℂ} {s:ℂ}
    (A:AnalyticAt ℂ U s) (B:AnalyticAt ℂ C s)
    (Z:U s=0) (D:deriv U s≠0) (N:C s≠0):
    MeromorphicAt (fun z=>C z/U z) s∧meromorphicOrderAt (fun z=>C z/U z) s=(-1):=by
  refine ⟨B.meromorphicAt.div A.meromorphicAt,?_⟩
  change meromorphicOrderAt (C/U) s=(-1)
  rw [meromorphicOrderAt_div B.meromorphicAt A.meromorphicAt,
    A.meromorphicOrderAt_eq,B.meromorphicOrderAt_eq,
    A.analyticOrderAt_eq_one_of_zero_deriv_ne_zero Z D,B.analyticOrderAt_eq_zero.mpr N]
  norm_num

end AdS4CFT3.Planar.Hydro.FiniteKStability
