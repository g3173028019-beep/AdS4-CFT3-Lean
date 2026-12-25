import AdS4CFT3.DistantDiskFLMScalarWronskian
import AdS4CFT3.DistantDiskFLMScalarUVBranch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Boundary-selected normalized massive Green uniqueness in the ordinary branch

For Δ≥3/2, two solutions with the pure s^{-Δ} boundary behavior
and the corresponding first derivative have zero mutual boundary
Wronskian. The bounded power s^{3−2Δ} multiplies a bracket
whose leading coefficients cancel exactly, including the BF point.
Thus the normalized ordinary Euclidean Green kernel is unique in
this class. For Δ<3/2 (alternate quantization) the same leading
power alone is insufficient; the zero mutual boundary-current
condition is required explicitly as in the preceding theorem.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

theorem wronskian_uv_factor {d s : ℝ} (P : 0<s) (F F1 G G1 : ℝ→ℝ):
    invariantWronskian F F1 G G1 s=
      s^(3-2*d)*(1-invariantArgument s)^2*
      ((s^(d+1)*F1 s)*(s^d*G s)-(s^d*F s)*(s^(d+1)*G1 s)) := by
  have A:s^(3-2*d)*(s^(d+1)*s^d)=s^4:=by
    rw [←rpow_add P,←rpow_add P,show 3-2*d+(d+1+d)=(4:ℝ) by ring]
    norm_num [rpow_natCast]
  have B:s^(3-2*d)*(s^(d+1)*s^d)*(1-invariantArgument s)^2=(s^2-1)^2:=by
    rw [A];unfold invariantArgument;field_simp [P.ne'] <;>ring
  unfold invariantWronskian
  linear_combination (F s*G1 s-F1 s*G s)*B

theorem ordinary_boundary_current_vanishes {d A C : ℝ} (D : 3/2≤d)
    {F F1 G G1 : ℝ→ℝ}
    (F0 : Tendsto (fun s:ℝ=>s^d*F s) atTop (𝓝 A))
    (F' : Tendsto (fun s:ℝ=>s^(d+1)*F1 s) atTop (𝓝 (-d*A)))
    (G0 : Tendsto (fun s:ℝ=>s^d*G s) atTop (𝓝 C))
    (G' : Tendsto (fun s:ℝ=>s^(d+1)*G1 s) atTop (𝓝 (-d*C))) :
    Tendsto (invariantWronskian F F1 G G1) atTop (𝓝 0) := by
  have Q:∃a:ℝ,Tendsto (fun s:ℝ=>s^(3-2*d)) atTop (𝓝 a) := by
    by_cases E:d=3/2
    · subst d; exact ⟨1,by norm_num⟩
    · have W:3/2<d:=lt_of_le_of_ne D (Ne.symm E)
      have V:0<2*d-3:=by linarith only [W]
      refine ⟨0,?_⟩
      simpa only [show -(2*d-3)=3-2*d by ring] using tendsto_rpow_neg_atTop V
  obtain ⟨a,L⟩:=Q
  have H:=(F'.mul G0).sub (F0.mul G')
  rw [show -d*A*C-A*(-d*C)=0 by ring] at H
  have T:=(L.mul ((argument_tends_zero.const_sub 1).pow 2)).mul H
  rw [mul_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
  exact (wronskian_uv_factor S F F1 G G1).symm

theorem standard_green_unique {d L A : ℝ} (D : 3/2≤d) (P : 0<L)
    {F F1 F2 : ℝ→ℝ} (H : ChordJets F F1 F2) (E : RadialEquation (d*(d-3)) F F1 F2)
    (F0 : Tendsto (fun s:ℝ=>s^d*F s) atTop (𝓝 A))
    (F' : Tendsto (fun s:ℝ=>s^(d+1)*F1 s) atTop (𝓝 (-d*A)))
    (source : Tendsto (fun s:ℝ=>(s-1)*F s) (𝓝[>] (1:ℝ)) (𝓝 (1/(8*π^2*L^2)))) :
    EqOn F (normalizedGreen d L) (Ioi 1) := by
  have D0:1/2<d:=by linarith only [D]
  let G1:=fun s=>greenNormalization d L*invariantGreenD d s
  let G2:=fun s=>greenNormalization d L*invariantGreenDD d s
  have J:ChordJets (normalizedGreen d L) G1 G2:=normalized_green_jets D0
  have K:RadialEquation (d*(d-3)) (normalizedGreen d L) G1 G2:=by
    intro s S;unfold G1 G2 normalizedGreen
    linear_combination greenNormalization d L*invariant_green_equation D0 S
  have V : Tendsto (fun s:ℝ=>s^(d+1)*G1 s) atTop (𝓝 (-d*greenNormalization d L)) := by
    apply (actual_uv_boundary_slope_coefficient (L:=L) D0).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with s S
    rw [(J.value s S).deriv]
  have B:=ordinary_boundary_current_vanishes D F0 F' (actual_uv_boundary_coefficient (L:=L) D0) V
  exact unique_normalized_radial_kernel H J E K (fun s S=>(positive_actual_green D0 P S).ne') B
    (show (1:ℝ)/(8*π^2*L^2)≠0 by positivity) source (exact_normalized_invariant_pole D0 P)

#print axioms standard_green_unique
end AdS4CFT3.DistantDiskFLM.ScalarGreen
