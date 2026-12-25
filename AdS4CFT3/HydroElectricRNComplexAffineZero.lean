import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
/-!
# Complex root existence from uniform simple affine limit
A holomorphic function with boundary modulus at least m>0
and center modulus less than m must have a zero inside the
disk: otherwise its reciprocal is holomorphic and violates
the maximum-modulus principle. This is the simple-affine
existence consequence normally obtained from Rouché,
proved here directly using the available Mathlib maximum
modulus theorem. No argument-principle assumption is needed.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter Metric
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

theorem complex_zero_of_boundary_lower {f:ℂ→ℂ} {c:ℂ} {r m:ℝ} (hr:0<r) (hm:0<m)
    (D:DiffContOnCl ℂ f (ball c r))
    (B:∀z∈sphere c r,m≤‖f z‖) (C:‖f c‖<m):
    ∃z∈ball c r,f z=0:=by
  by_contra H
  push_neg at H
  have N:∀z∈closure (ball c r),f z≠0:=by
    intro z Z
    by_cases Zi:z∈ball c r
    · exact H z Zi
    · have Zb:z∈closedBall c r:=by rw [←_root_.closure_ball c hr.ne'];exact Z
      have Zs:z∈sphere c r:=by
        rw [←closedBall_sdiff_ball]
        exact ⟨Zb,Zi⟩
      exact norm_pos_iff.mp (hm.trans_le (B z Zs))
  have ID:DiffContOnCl ℂ (fun z=>(f z)⁻¹) (ball c r):=
    ⟨D.differentiableOn.inv (fun z Z=>N z (subset_closure Z)),D.continuousOn.inv₀ N⟩
  have BD:∀z∈frontier (ball c r),‖(f z)⁻¹‖≤1/m:=by
    intro z Z
    rw [norm_inv,inv_eq_one_div]
    exact one_div_le_one_div_of_le hm (B z (frontier_ball_subset_sphere Z))
  have Zc:c∈ball c r:=mem_ball_self hr
  have V:=Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ID BD (subset_closure Zc)
  rw [norm_inv,inv_eq_one_div] at V
  have fn:0<‖f c‖:=norm_pos_iff.mpr (H c Zc)
  exact (not_lt_of_ge V) (one_div_lt_one_div_of_lt fn C)

theorem complex_zero_eventually_of_uniform_affine {ι:Type*} {l:Filter ι}
    {F:ι→ℂ→ℂ} {c:ℂ} {r:ℝ} (hr:0<r)
    (D:∀ᶠ i in l,DiffContOnCl ℂ (F i) (ball c r))
    (U:TendstoUniformlyOn F (fun z=>z-c) l (closedBall c r)):
    ∀ᶠ i in l,∃z∈ball c r,F i z=0:=by
  rw [Metric.tendstoUniformlyOn_iff] at U
  filter_upwards [D,U (r/4) (by positivity)] with i Di Ui
  apply complex_zero_of_boundary_lower hr (show 0<r/2 by positivity) Di
  · intro z Z
    have E:=Ui z (sphere_subset_closedBall Z)
    rw [dist_eq_norm] at E
    have H:‖z-c‖=r:=by simpa only [mem_sphere,dist_eq_norm] using Z
    have T:=norm_le_norm_add_norm_sub (F i z) (z-c)
    rw [norm_sub_rev (F i z) (z-c)] at T
    linarith
  · have E:=Ui c (mem_closedBall_self hr.le)
    simp only [sub_self,dist_zero_left] at E
    linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability
