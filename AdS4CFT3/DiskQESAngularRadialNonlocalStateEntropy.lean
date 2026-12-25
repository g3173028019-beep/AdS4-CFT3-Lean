import AdS4CFT3.DiskQESAngularRadialNonlocalSource

/-!
# Actual rank-one nonlocal positive state entropy on the entire physical disk
For an explicitly supplied nonlocal radial profile P,
the actual full-disk entropy is
S[z]=<F0,z>+γ<P,z>²/2, γ=λ/(2π)≥0.
Its actual directional force contains the full-disk rank-one
positive Hessian. This functional is globally convex
on the physical L² height space; no restriction to radial
test heights is imposed. The angular normalization is
necessary to match the actual radial kernel source.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalRankOneStateEntropy (F0 P : DiskGradientL2) (γ : ℝ) (z : DiskGradientL2):ℝ :=
  inner ℝ F0 z+γ*(inner ℝ P z)^2/2

def physicalRankOneStateForce (F0 P : DiskGradientL2) (γ : ℝ) (z : DiskGradientL2):DiskGradientL2 :=
  F0+(γ*inner ℝ P z) • P

theorem physical_rank_one_state_line_expansion (F0 P : DiskGradientL2) (γ : ℝ)
    (z w : DiskGradientL2) (s : ℝ):
    physicalRankOneStateEntropy F0 P γ (z+s • w)=physicalRankOneStateEntropy F0 P γ z+
      s*inner ℝ (physicalRankOneStateForce F0 P γ z) w+(γ*(inner ℝ P w)^2/2)*s^2 := by
  unfold physicalRankOneStateEntropy physicalRankOneStateForce
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem physical_rank_one_state_directional_force (F0 P : DiskGradientL2) (γ : ℝ) (z : DiskGradientL2):
    StateDirectionalForceAt (physicalRankOneStateEntropy F0 P γ) z (physicalRankOneStateForce F0 P γ z) := by
  intro w
  have E:(fun s:ℝ=>physicalRankOneStateEntropy F0 P γ (z+s • w))=
      fun s=>physicalRankOneStateEntropy F0 P γ z+s*inner ℝ (physicalRankOneStateForce F0 P γ z) w+
        (γ*(inner ℝ P w)^2/2)*s^2:=funext (physical_rank_one_state_line_expansion F0 P γ z w)
  rw [E]
  have L:=(((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ (physicalRankOneStateForce F0 P γ z) w)).const_add
    (physicalRankOneStateEntropy F0 P γ z)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).const_mul (γ*(inner ℝ P w)^2/2))
  convert L using 1
  · funext s; rfl
  · norm_num

theorem physical_rank_one_state_entropy_convex (F0 P : DiskGradientL2) {γ : ℝ} (L : 0≤γ):
    ConvexOn ℝ univ (physicalRankOneStateEntropy F0 P γ) := by
  refine ⟨convex_univ,?_⟩
  intro x X y Y a b A B AB
  have Ex:a • x+b • y=x+b • (y-x):=by
    rw [show a=1-b by linarith only [AB]]
    module
  have Ey:y=x+(1:ℝ) • (y-x):=by simp
  have M:=physical_rank_one_state_line_expansion F0 P γ x (y-x) b
  have K:=physical_rank_one_state_line_expansion F0 P γ x (y-x) 1
  rw [←Ex] at M
  rw [←Ey] at K
  simp only [one_mul,one_pow,smul_eq_mul] at K ⊢
  rw [M,K]
  have Q:0≤γ*(inner ℝ P (y-x))^2:=mul_nonneg L (sq_nonneg _)
  have C:0≤a*b*(γ*(inner ℝ P (y-x))^2):=mul_nonneg (mul_nonneg A B) Q
  rw [show a=1-b by linarith only [AB]] at C ⊢
  nlinarith only [C]

def radialNonlocalStateEntropy {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P):DiskGradientL2→ℝ :=
  physicalRankOneStateEntropy (radialProfileDiskL2 S.baseL2) (radialProfileDiskL2 S.profileL2) (l/(2*π))

def radialNonlocalStateForce {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P):DiskGradientL2→DiskGradientL2 :=
  physicalRankOneStateForce (radialProfileDiskL2 S.baseL2) (radialProfileDiskL2 S.profileL2) (l/(2*π))

theorem radial_nonlocal_state_directional_force {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P) (z : DiskGradientL2):
    StateDirectionalForceAt (radialNonlocalStateEntropy S) z (radialNonlocalStateForce S z) :=
  physical_rank_one_state_directional_force _ _ _ _

theorem radial_nonlocal_state_entropy_convex {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P):ConvexOn ℝ univ (radialNonlocalStateEntropy S) :=
  physical_rank_one_state_entropy_convex _ _ (div_nonneg S.lambdaNonneg (mul_nonneg (by norm_num) pi_pos.le))

theorem radial_nonlocal_state_actual_representative {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P):
    ActualRadialStateRepresentative (radial_nonlocal_source_small_response S) (radialNonlocalStateForce S) := by
  intro v
  let T:=radial_general_feedback_affine_source (radial_nonlocal_source_small_response S) v
  let A:=radialProfileDiskL2 S.baseL2
  let B:=radialProfileDiskL2 S.profileL2
  change A+(l/(2*π)*inner ℝ B (radialClosedHeightDiskL2 v.1)) • B=radialAffineDiskForce T
  rw [radial_profile_actual_disk_moment S.profileL2]
  have E:l/(2*π)*(2*π*radialProfileMoment P v.1)=l*radialProfileMoment P v.1:=by
    field_simp [pi_ne_zero]
  rw [E]
  let c:=l*radialProfileMoment P v.1
  apply Lp.ext
  have HA:MemLp (fun x:ℝ×ℝ=>F0 x.1) 2 diskMeasure:=by
    haveI : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance
    exact S.baseL2.comp_fst fullCircleVolume
  have HB:MemLp (fun x:ℝ×ℝ=>P x.1) 2 diskMeasure:=by
    haveI : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance
    exact S.profileL2.comp_fst fullCircleVolume
  filter_upwards [HA.coeFn_toLp,HB.coeFn_toLp,(radial_affine_disk_source_memLp T).coeFn_toLp,
    Lp.coeFn_add A (c • B),Lp.coeFn_smul c B] with x A0 B0 C0 D0 E0
  change (A+c • B) x=radialAffineDiskForce T x
  change A x=F0 x.1 at A0
  change B x=P x.1 at B0
  change radialAffineDiskForce T x=radialNonlocalSource F0 P l v.1 x.1 at C0
  change (A+c • B) x=A x+(c • B) x at D0
  change (c • B) x=c*B x at E0
  rw [D0,A0,E0,B0,C0]
  rfl

#print axioms physical_rank_one_state_directional_force
#print axioms physical_rank_one_state_entropy_convex
#print axioms radial_nonlocal_state_actual_representative
end AdS4CFT3.DiskQES.Angular
