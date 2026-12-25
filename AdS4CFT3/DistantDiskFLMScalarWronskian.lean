import AdS4CFT3.DistantDiskFLMScalarNormalizedGreen
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The conserved radial Green Wronskian and uniqueness from boundary work

The Euclidean invariant scalar equation has the exact constant
Wronskian (s²-1)² (F'G-FG'). Two actual differentiable solutions
with zero mutual radial current are proportional on the connected
physical invariant interval s>1. A nonzero local unit source fixes
the proportionality. This is an ODE boundary-domain statement;
the selected quantization must enforce the vanishing mutual
Wronskian, not merely posit that the two leading powers agree.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

def invariantWronskian (F F1 G G1 : ℝ→ℝ) (s : ℝ) :=
  (s^2-1)^2*(F1 s*G s-F s*G1 s)

def RadialEquation (m2 : ℝ) (F F1 F2 : ℝ→ℝ) : Prop :=
  ∀s>1,(s^2-1)*F2 s+4*s*F1 s-m2*F s=0

theorem wronskian_d {m2 : ℝ} {F F1 F2 G G1 G2 : ℝ→ℝ}
    (H : ChordJets F F1 F2) (J : ChordJets G G1 G2)
    (E : RadialEquation m2 F F1 F2) (K : RadialEquation m2 G G1 G2) {s : ℝ} (S : 1<s):
    HasDerivAt (invariantWronskian F F1 G G1) 0 s := by
  have A:=((H.slope s S).fun_mul (J.value s S)).fun_sub ((H.value s S).fun_mul (J.slope s S))
  have B:=(((hasDerivAt_id' s).fun_pow 2).sub_const 1).fun_pow 2
  unfold invariantWronskian
  apply (B.fun_mul A).congr_deriv
  linear_combination ((s^2-1)*G s)*E s S-((s^2-1)*F s)*K s S

theorem invariant_wronskian_constant {m2 : ℝ} {F F1 F2 G G1 G2 : ℝ→ℝ}
    (H : ChordJets F F1 F2) (J : ChordJets G G1 G2)
    (E : RadialEquation m2 F F1 F2) (K : RadialEquation m2 G G1 G2):
    EqOn (invariantWronskian F F1 G G1) (fun _=>invariantWronskian F F1 G G1 2) (Ioi 1) := by
  apply isOpen_Ioi.eqOn_of_deriv_eq (x:=(2:ℝ)) (convex_Ioi (1:ℝ)).isPreconnected
  · intro s S;exact (wronskian_d H J E K S).differentiableAt.differentiableWithinAt
  · intro s S;exact (differentiableAt_const _).differentiableWithinAt
  · intro s S;rw [(wronskian_d H J E K S).deriv,deriv_const]
  · norm_num
  · rfl

theorem no_boundary_wronskian {m2 : ℝ} {F F1 F2 G G1 G2 : ℝ→ℝ}
    (H : ChordJets F F1 F2) (J : ChordJets G G1 G2)
    (E : RadialEquation m2 F F1 F2) (K : RadialEquation m2 G G1 G2)
    (B : Tendsto (invariantWronskian F F1 G G1) atTop (𝓝 0)):
    EqOn (invariantWronskian F F1 G G1) 0 (Ioi 1) := by
  have C:=invariant_wronskian_constant H J E K
  have L : Tendsto (invariantWronskian F F1 G G1) atTop (𝓝 (invariantWronskian F F1 G G1 2)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with s S
    exact (C S).symm
  have A:=tendsto_nhds_unique L B
  intro s S;rw [C S,A];rfl

theorem radial_solutions_proportional {F F1 F2 G G1 G2 : ℝ→ℝ}
    (H : ChordJets F F1 F2) (J : ChordJets G G1 G2)
    (P : ∀s>1,G s≠0) (W : EqOn (invariantWronskian F F1 G G1) 0 (Ioi 1)):
    EqOn F (fun s=>F 2/G 2*G s) (Ioi 1) := by
  have Z (s:ℝ) (S:1<s):HasDerivAt (fun t=>F t/G t) 0 s := by
    have B:0<s^2-1:=by nlinarith only [S,sq_nonneg (s-1)]
    have A: (s^2-1)^2≠0:=pow_ne_zero 2 B.ne'
    have E:=W S
    change (s^2-1)^2*(F1 s*G s-F s*G1 s)=0 at E
    have D: F1 s*G s-F s*G1 s=0:=(mul_eq_zero.mp E).resolve_left A
    apply ((H.value s S).fun_div (J.value s S) (P s S)).congr_deriv
    rw [D,zero_div]
  have R : EqOn (fun s=>F s/G s) (fun _=>F 2/G 2) (Ioi (1:ℝ)) := by
    apply isOpen_Ioi.eqOn_of_deriv_eq (x:=(2:ℝ)) (convex_Ioi (1:ℝ)).isPreconnected
    · intro s S;exact (Z s S).differentiableAt.differentiableWithinAt
    · intro s S;exact (differentiableAt_const _).differentiableWithinAt
    · intro s S;rw [(Z s S).deriv,deriv_const]
    · norm_num
    · rfl
  intro s S
  exact (div_eq_iff (P s S)).mp (R S)

theorem unique_normalized_radial_kernel {m2 : ℝ} {F F1 F2 G G1 G2 : ℝ→ℝ}
    (H : ChordJets F F1 F2) (J : ChordJets G G1 G2)
    (E : RadialEquation m2 F F1 F2) (K : RadialEquation m2 G G1 G2)
    (P : ∀s>1,G s≠0)
    (B : Tendsto (invariantWronskian F F1 G G1) atTop (𝓝 0))
    {C : ℝ} (C0:C≠0)
    (LF : Tendsto (fun s:ℝ=>(s-1)*F s) (𝓝[>] (1:ℝ)) (𝓝 C))
    (LG : Tendsto (fun s:ℝ=>(s-1)*G s) (𝓝[>] (1:ℝ)) (𝓝 C)) :
    EqOn F G (Ioi 1) := by
  have R:=radial_solutions_proportional H J P (no_boundary_wronskian H J E K B)
  have V : Tendsto (fun s:ℝ=>(s-1)*F s) (𝓝[>] (1:ℝ)) (𝓝 (F 2/G 2*C)) := by
    apply (LG.const_mul (F 2/G 2)).congr'
    filter_upwards [self_mem_nhdsWithin] with s (S:1<s)
    rw [R S];ring
  have E0:=tendsto_nhds_unique V LF
  have W:F 2/G 2=1:=by exact (mul_left_inj' C0).mp (by simpa only [one_mul] using E0)
  intro s S;rw [R S,W];simp only [one_mul]

#print axioms unique_normalized_radial_kernel
end AdS4CFT3.DistantDiskFLM.ScalarGreen
