import AdS4CFT3.D4FluxActualFormHomogeneousShellRank
import AdS4CFT3.D4FluxAmbientRadiusPowerLaplacian
import AdS4CFT3.D4FluxAmbientHarmonicFormSpaces

/-! # Actual homogeneous form Laplacian is surjective onto degree two lower

A negative real Euler eigenvalue has no nonzero actual tensor
polynomial. The true Laplacian therefore annihilates degrees
zero and one. For arbitrary n, radial powers have explicit
Laplacian coefficient 4(j+1)(n+j+4). Inductively correct the
unwanted radial-power multiple of the lower-degree Laplacian.
The finite lower-degree recursion yields a genuine homogeneous
polynomial preimage of every target form with unchanged exterior
grade, not an assumed harmonic-dimension theorem. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormLaplacianSurjectivity
open D4FluxAmbientFormOscillator (End euler degree lap)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualFormHomogeneousShellRank (Index tensorBasis euler_coeff)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open D4FluxAmbientRadiusPowerLaplacian (radiusPower radius_zero radius_succ radius_commute radius_euler radius_grade lap_euler lap_grade lap_radiusPower)

theorem negative_euler_zero {z:ℂ} {T:Form} (h:euler actual T=z • T) (hn:z.re < 0):T=0:=by
  apply tensorBasis.repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply]
  by_contra H
  have E:=congrArg (fun x:Form=>tensorBasis.repr x i) h
  change tensorBasis.repr (euler actual T) i=tensorBasis.repr (z • T) i at E
  rw [euler_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
  have K:=congrArg Complex.re (mul_right_cancel₀ H E)
  simp at K
  linarith [Nat.cast_nonneg (α:=ℝ) i.1.degree]

theorem lap_lower {n p:ℂ} {T:Form} (h:T∈homogeneous actual n p):
    lap actual T∈homogeneous actual (n-2) p:=by
  have H:=(homogeneous_mem actual _ _ _).mp h
  apply (homogeneous_mem actual _ _ _).mpr
  constructor
  · rw [lap_euler,H.1,map_smul,sub_smul]
  · rw [lap_grade,H.2,map_smul]
theorem lap_zero_small {n p:ℕ} {T:Form} (hn:n < 2)
    (h:T∈homogeneous actual (n:ℂ) (p:ℂ)):lap actual T=0:=by
  apply negative_euler_zero ((homogeneous_mem actual _ _ _).mp (lap_lower h)).1
  simp
  omega

theorem radius_hom {n p:ℂ} {T:Form} (h:T∈homogeneous actual n p) (j:ℕ):
    radiusPower actual j T∈homogeneous actual (n+2*(j:ℂ)) p:=by
  have H:=(homogeneous_mem actual _ _ _).mp h
  exact (homogeneous_mem actual _ _ _).mpr ⟨radius_euler actual H.1 j,by rw [radius_grade,H.2,map_smul]⟩
def coefficient (n j:ℕ):ℂ:=4*((j:ℂ)+1)*((n:ℂ)+(j:ℂ)+4)
theorem coefficient_ne (n j:ℕ):coefficient n j≠0:=by
  unfold coefficient
  exact_mod_cast (show 4*(j+1)*(n+j+4)≠0 by positivity)

theorem power_preimage_radius (n p:ℕ) (T:Form) (h:T∈homogeneous actual (n:ℂ) (p:ℂ)) (j:ℕ):
    ∃U∈homogeneous actual (n:ℂ) (p:ℂ),
      lap actual (radiusPower actual (j+1) U)=radiusPower actual j T:=by
  induction n using Nat.strong_induction_on generalizing T j with
  | ind n IH=>
    have H:=(homogeneous_mem actual _ _ _).mp h
    have L:lap actual (radiusPower actual (j+1) T)=
      radiusPower actual (j+1) (lap actual T)+coefficient n j • radiusPower actual j T:=
      lap_radiusPower actual H.1 j
    by_cases hn:n < 2
    · refine ⟨(coefficient n j)⁻¹ • T,(homogeneous actual _ _).smul_mem _ h,?_⟩
      rw [map_smul,map_smul,L,lap_zero_small hn h,map_zero,zero_add,smul_smul,inv_mul_cancel₀ (coefficient_ne n j),one_smul]
    · have hn':2≤n:=by omega
      have hLower:lap actual T∈homogeneous actual ((n-2:ℕ):ℂ) (p:ℂ):=by
        rw [Nat.cast_sub hn']
        exact lap_lower h
      obtain ⟨U,HU,EU⟩:=IH (n-2) (by omega) (lap actual T) hLower (j+1)
      have HV:radiusSquare actual U∈homogeneous actual (n:ℂ) (p:ℂ):=by
        have K:=radius_hom HU 1
        rw [show radiusPower actual 1 U=radiusSquare actual U from rfl,Nat.cast_sub hn'] at K
        push_cast at K
        convert K using 1 <;>ring
      refine ⟨(coefficient n j)⁻¹ • (T-radiusSquare actual U),
        (homogeneous actual _ _).smul_mem _ ((homogeneous actual _ _).sub_mem h HV),?_⟩
      rw [map_smul,map_smul,map_sub,map_sub,L,radius_commute,←radius_succ,EU,add_sub_cancel_left,
        smul_smul,inv_mul_cancel₀ (coefficient_ne n j),one_smul]
theorem power_preimage (n p:ℕ) (T:Form) (h:T∈homogeneous actual (n:ℂ) (p:ℂ)) (j:ℕ):
    ∃U∈homogeneous actual ((n:ℂ)+2*(j:ℂ)+2) (p:ℂ),
      lap actual U=radiusPower actual j T:=by
  obtain ⟨U,HU,EU⟩:=power_preimage_radius n p T h j
  refine ⟨radiusPower actual (j+1) U,?_,EU⟩
  have K:=radius_hom HU (j+1)
  rw [Nat.cast_succ,show (n:ℂ)+2*((j:ℂ)+1)=(n:ℂ)+2*(j:ℂ)+2 by ring] at K
  exact K

def lapMap (n p:ℕ):homogeneous actual ((n:ℂ)+2) (p:ℂ)→ₗ[ℂ] homogeneous actual (n:ℂ) (p:ℂ) where
  toFun T:=⟨lap actual T.1,by simpa using lap_lower T.2⟩
  map_add' T U:=Subtype.ext (map_add _ _ _)
  map_smul' r T:=Subtype.ext (map_smul _ _ _)
theorem lap_surjective (n p:ℕ):Function.Surjective (lapMap n p):=by
  intro T
  obtain ⟨U,HU,EU⟩:=power_preimage n p T.1 T.2 0
  have H:U∈homogeneous actual ((n:ℂ)+2) (p:ℂ):=by simpa using HU
  refine ⟨⟨U,H⟩,?_⟩
  apply Subtype.ext
  change lap actual U=T.1
  simpa [radius_zero] using EU

def harmonicKerEquiv (n p:ℕ):LinearMap.ker (lapMap n p)≃ₗ[ℂ] harmonic actual ((n:ℂ)+2) (p:ℂ) where
  toFun T:=⟨T.1.1,(harmonic_mem actual _ _ _).mpr ⟨
    (homogeneous_mem actual _ _ _).mp T.1.2,congrArg Subtype.val T.2⟩⟩
  invFun T:=⟨⟨T.1,(homogeneous_mem actual _ _ _).mpr ((harmonic_mem actual _ _ _).mp T.2).1⟩,
    Subtype.ext ((harmonic_mem actual _ _ _).mp T.2).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
end D4FluxActualFormLaplacianSurjectivity
#print axioms AdS4CFT3.D4FluxActualFormLaplacianSurjectivity.power_preimage
#print axioms AdS4CFT3.D4FluxActualFormLaplacianSurjectivity.lap_surjective
