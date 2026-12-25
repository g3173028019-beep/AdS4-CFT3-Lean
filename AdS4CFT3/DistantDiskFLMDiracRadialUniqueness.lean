import AdS4CFT3.DistantDiskFLMDiracRadialUV
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Completeness and uniqueness of the regular integer-mass radial branch

Any differentiable solution of the coupled Dirac radial system
on z>0 decomposes with constant coefficients in the two constructed
fundamental branches. This follows from the exact nonzero conserved
Wronskian, not an imposed regularity hypothesis at a finite cutoff.
The growing coefficient must vanish for a solution with decaying
first chiral amplitude at infinity. The UV source normalization
then fixes the remaining amplitude uniquely.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracRadial

theorem constant_wronskians {p m : ℝ} {Y Z : Pair} (A : Solution p m Y) (B : Solution p m Z) :
    ∃c:ℝ, ∀z>0,wronskian Y Z z=c := by
  obtain ⟨c,C⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z (Z0:z∈Ioi (0:ℝ))=>(wronskian_d A B Z0).differentiableAt.differentiableWithinAt)
    (fun z (Z0:z∈Ioi (0:ℝ))=>(wronskian_d A B Z0).deriv)
  exact ⟨c,fun z Z0=>C z Z0⟩

theorem span_all_solutions {p : ℝ} (P : 0<p) (m : ℕ) {Y : Pair} (H : Solution p m Y) :
    ∃a b:ℝ,∀z>0,Y.f z=a*(decaying p m).f z+b*(growing p m).f z ∧
      Y.g z=a*(decaying p m).g z+b*(growing p m).g z := by
  have D : Solution p (m:ℝ) (decaying p m):=branch_solution P (-1) (by norm_num) m
  have G : Solution p (m:ℝ) (growing p m):=branch_solution P 1 (by norm_num) m
  obtain ⟨a,A⟩:=constant_wronskians H G
  obtain ⟨b,B⟩:=constant_wronskians D H
  let W:=2*(-1:ℝ)^m
  have W0 : W≠0 := by unfold W; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  refine ⟨a/W,b/W,fun z Z=>?_⟩
  have Wz : wronskian (decaying p m) (growing p m) z=W:=fundamental_wronskian p z m
  have Q:=branch_initial_data p z m (Y.f z) (Y.g z)
  change _ ∧ _ at Q
  have A0 : fromData (decaying p m) (growing p m) (Y.f z) (Y.g z) z=(a/W,b/W) := by
    unfold fromData; rw [Wz]; congr 1 <;> unfold wronskian at A B <;> first | rw [A z Z] | rw [B z Z]
  have Q' := unique_initial_coeffs (Y:=decaying p m) (Z:=growing p m) (u:=Y.f z) (v:=Y.g z)
    (show wronskian (decaying p m) (growing p m) z≠0 by rwa [Wz]) 
  dsimp only at Q'; rw [A0] at Q'; exact ⟨Q'.1.symm,Q'.2.symm⟩

theorem normalized_decay {p : ℝ} (P : 0<p) {Y : Pair}
    (H : Tendsto Y.f atTop (𝓝 0)) : Tendsto (fun z=>Y.f z/exp (p*z)) atTop (𝓝 0) := by
  have T : Tendsto (fun z:ℝ=>p*z) atTop atTop := (tendsto_const_mul_atTop_of_pos P).2 tendsto_id
  have E:=tendsto_inv_atTop_zero.comp (tendsto_exp_atTop.comp T)
  have J:=H.mul E
  simpa [Function.comp_apply,div_eq_mul_inv] using J

theorem unique_regular_branch {p : ℝ} (P : 0<p) (m : ℕ) {Y : Pair} (H : Solution p m Y)
    (R : Tendsto Y.f atTop (𝓝 0)) :
    ∃a:ℝ,∀z>0,Y.f z=a*(decaying p m).f z ∧ Y.g z=a*(decaying p m).g z := by
  obtain ⟨a,b,C⟩:=span_all_solutions P m H
  have A:=normalized_decay P (decay_at_infinity P m).1
  have B:=growing_normalized P m
  have K:=(A.const_mul a).add (B.const_mul b); rw [mul_zero,zero_add] at K
  have E : Tendsto (fun z=>Y.f z/exp (p*z)) atTop (𝓝 (b*(-1:ℝ)^m)) := by
    apply K.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with z Z
    rw [(C z Z).1]; ring
  have b0 : b=0 := (mul_eq_zero.mp (tendsto_nhds_unique E (normalized_decay P R))).resolve_right (pow_ne_zero _ (by norm_num))
  exact ⟨a,fun z Z=>by simpa [b0] using C z Z⟩

theorem normalized_UV_regular {p : ℝ} (P : 0<p) (m : ℕ) {Y : Pair} (H : Solution p m Y)
    (R : Tendsto Y.f atTop (𝓝 0)) {s : ℝ}
    (U : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 s)) :
    ∀z>0,Y.f z=s/(-leading m/p^m)*(decaying p m).f z ∧
      Y.g z=s/(-leading m/p^m)*(decaying p m).g z := by
  obtain ⟨a,A⟩:=unique_regular_branch P m H R
  have K:=(actual_source_limit P m).const_mul a
  have J : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 (a*(-leading m/p^m))) := by
    apply K.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
    rw [(A z Z).2]; ring
  have aeq : a=s/(-leading m/p^m) := (eq_div_iff (source_ne_zero P m)).mpr (tendsto_nhds_unique J U)
  intro z Z; simpa [←aeq] using A z Z

#print axioms span_all_solutions
#print axioms unique_regular_branch
#print axioms normalized_UV_regular
end AdS4CFT3.DistantDiskFLM.DiracRadial
