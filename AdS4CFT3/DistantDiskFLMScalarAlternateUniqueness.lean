import AdS4CFT3.DistantDiskFLMScalarAlternateUV
import AdS4CFT3.DistantDiskFLMScalarWronskian

/-!
# Alternate Green uniqueness from the absence of the shadow mode

The explicit branch satisfies shadow-scaled value/slope remainders
tending to zero. For 1/2<Δ<3/2 this is the additional alternate
boundary condition not contained in the leading power alone.
For a second solution with the same pure alternate asymptotic and
unit local source, subtract the appropriate multiple of the
explicit branch. The resulting actual radial Wronskian vanishes
at the boundary and the normalized physical solution is unique.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

theorem shadow_wronskian_factor {d s : ℝ} (P : 0<s) (F F1 G G1 : ℝ→ℝ):
    invariantWronskian F F1 G G1 s=
      (1-invariantArgument s)^2*
        ((s^(4-d)*F1 s)*(s^d*G s)-(s^(3-d)*F s)*(s^(d+1)*G1 s)) := by
  have A:s^(4-d)*s^d=s^4:=by rw [←rpow_add P,show 4-d+d=(4:ℝ) by ring];norm_num [rpow_natCast]
  have B:s^(3-d)*s^(d+1)=s^4:=by rw [←rpow_add P,show 3-d+(d+1)=(4:ℝ) by ring];norm_num [rpow_natCast]
  have E:(1-invariantArgument s)^2*s^4=(s^2-1)^2:=by
    unfold invariantArgument;field_simp [P.ne'] <;>ring
  unfold invariantWronskian
  rw [show (1-invariantArgument s)^2*((s^(4-d)*F1 s)*(s^d*G s)-(s^(3-d)*F s)*(s^(d+1)*G1 s))=
    (1-invariantArgument s)^2*((s^(4-d)*s^d)*(F1 s*G s)-(s^(3-d)*s^(d+1))*(F s*G1 s)) by ring,A,B,
    show (1-invariantArgument s)^2*(s^4*(F1 s*G s)-s^4*(F s*G1 s))=
      ((1-invariantArgument s)^2*s^4)*(F1 s*G s-F s*G1 s) by ring,E]

theorem subtract_branch_wronskian (a : ℝ) (F F1 G G1 : ℝ→ℝ) :
    invariantWronskian (fun s=>F s-a*G s) (fun s=>F1 s-a*G1 s) G G1=
      invariantWronskian F F1 G G1 := by
  funext s;unfold invariantWronskian;ring

theorem alternate_green_unique {d L A : ℝ} (D : 1/2<d) (P : 0<L)
    {F F1 F2 : ℝ→ℝ} (H : ChordJets F F1 F2) (E : RadialEquation (d*(d-3)) F F1 F2)
    (F0 : Tendsto (fun s:ℝ=>s^(3-d)*(F s-A*s^(-d))) atTop (𝓝 0))
    (F' : Tendsto (fun s:ℝ=>s^(4-d)*(F1 s+d*A*s^(-d-1))) atTop (𝓝 0))
    (source : Tendsto (fun s:ℝ=>(s-1)*F s) (𝓝[>] (1:ℝ)) (𝓝 (1/(8*π^2*L^2)))) :
    EqOn F (normalizedGreen d L) (Ioi 1) := by
  let c:=greenNormalization d L
  let a:=A/c
  let G:=normalizedGreen d L
  let G1:=fun s=>greenNormalization d L*invariantGreenD d s
  let G2:=fun s=>greenNormalization d L*invariantGreenDD d s
  have C:0<c:=normalized_constant_pos D P
  have Ca:a*c=A:=by unfold a;field_simp [C.ne']
  have J:ChordJets G G1 G2:=normalized_green_jets D
  have K:RadialEquation (d*(d-3)) G G1 G2:=by
    intro s S;unfold G G1 G2 normalizedGreen
    linear_combination greenNormalization d L*invariant_green_equation D S
  have Y:=shadow_scaled_value_remainder (L:=L) D
  have Z : Tendsto (fun s:ℝ=>s^(4-d)*(G1 s+d*c*s^(-d-1))) atTop (𝓝 0) := by
    apply (shadow_scaled_derivative_remainder (L:=L) D).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with s S
    rw [(J.value s S).deriv]
  have U := F0.sub (Y.const_mul a);rw [mul_zero,sub_zero] at U
  have V := F'.sub (Z.const_mul a);rw [mul_zero,sub_zero] at V
  have U0:Tendsto (fun s:ℝ=>s^(3-d)*(F s-a*G s)) atTop (𝓝 0) := by
    apply U.congr;intro s
    change s^(3-d)*(F s-A*s^(-d))-a*(s^(3-d)*(G s-c*s^(-d)))=_
    linear_combination s^(3-d)*s^(-d)*Ca
  have U1:Tendsto (fun s:ℝ=>s^(4-d)*(F1 s-a*G1 s)) atTop (𝓝 0) := by
    apply V.congr;intro s
    change s^(4-d)*(F1 s+d*A*s^(-d-1))-a*(s^(4-d)*(G1 s+d*c*s^(-d-1)))=_
    linear_combination -(s^(4-d)*d*s^(-d-1))*Ca
  have B0:=actual_uv_boundary_coefficient (L:=L) D
  have B1:Tendsto (fun s:ℝ=>s^(d+1)*G1 s) atTop (𝓝 (-d*c)) := by
    apply (actual_uv_boundary_slope_coefficient (L:=L) D).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with s S
    rw [(J.value s S).deriv]
  have W:= (U1.mul B0).sub (U0.mul B1);rw [zero_mul,zero_mul,sub_zero] at W
  have V1:=((argument_tends_zero.const_sub 1).pow 2).mul W;rw [mul_zero] at V1
  have B:Tendsto (invariantWronskian F F1 G G1) atTop (𝓝 0) := by
    apply V1.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
    rw [←subtract_branch_wronskian a F F1 G G1,shadow_wronskian_factor S]
  exact unique_normalized_radial_kernel H J E K (fun s S=>(positive_actual_green D P S).ne') B
    (by positivity : (1:ℝ)/(8*π^2*L^2)≠0) source (exact_normalized_invariant_pole D P)

#print axioms alternate_green_unique
end AdS4CFT3.DistantDiskFLM.ScalarGreen
