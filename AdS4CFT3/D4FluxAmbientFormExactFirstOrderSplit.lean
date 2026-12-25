import AdS4CFT3.D4FluxAmbientFormExactDCSplit

/-! # The actual four-piece harmonic form Fischer decomposition

On the harmonic dδ-kernel both first derivatives are joint
closed/coclosed. The two independent Cartan sections are radial
insertion for the exterior derivative and radial creation for
the codifferential. Their other first derivative vanishes,
making the product section exact. Its common kernel is precisely
the original joint closed/coclosed space. Composing with the
mixed dδ splitting gives a linear equivalence of the actual
harmonic layer with four explicit joint differential kernels. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientFormExactFirstOrderSplit
open D4FluxAmbientFormOscillator D4FluxAmbientTangentialHarmonicFormLift
open D4FluxAmbientHarmonicFormSpaces D4FluxAmbientMixedHarmonicLift
open D4FluxAmbientFormExactDCSplit
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)

abbrev FirstPair (n p:ℂ):=closedCoclosed A (n-1) (p+1) × closedCoclosed A (n-1) (p-1)
def firstMap (n p:ℂ):dcKernel A n p→ₗ[ℂ] FirstPair A n p where
  toFun T:=(
    ⟨exterior A T.1,derivative_joint_of_dc_zero A ((dcKernel_mem A _ _ _).mp T.2).1
      ((dcKernel_mem A _ _ _).mp T.2).2⟩,
    ⟨codiff A T.1,contraction_joint_of_dc_zero A ((dcKernel_mem A _ _ _).mp T.2).1
      ((dcKernel_mem A _ _ _).mp T.2).2⟩)
  map_add' T U:=Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
  map_smul' r T:=Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _))

theorem radial_section_mem {n p:ℂ} {T:V} (h:T∈closedCoclosed A (n-1) (p+1)):
    radial A T∈dcKernel A n p:=by
  apply (dcKernel_mem A _ _ _).mpr
  refine ⟨?_,?_⟩
  · simpa using joint_radial_harmonic A h
  · rw [joint_c_radial A h,map_zero]
theorem wedge_section_mem {n p:ℂ} {T:V} (h:T∈closedCoclosed A (n-1) (p-1)):
    wedgeRadial A T∈dcKernel A n p:=by
  apply (dcKernel_mem A _ _ _).mpr
  refine ⟨?_,?_⟩
  · simpa using joint_wedge_harmonic A h
  · rw [joint_c_wedge A h,map_smul,((closed_mem A _ _ _).mp h).1.2,smul_zero]

def firstSection (n p:ℂ):FirstPair A n p→ₗ[ℂ] dcKernel A n p where
  toFun uv:=⟨(n+p)⁻¹ • radial A uv.1.1+(n+8-p)⁻¹ • wedgeRadial A uv.2.1,
    (dcKernel A n p).add_mem
      ((dcKernel A n p).smul_mem _ (radial_section_mem A uv.1.2))
      ((dcKernel A n p).smul_mem _ (wedge_section_mem A uv.2.2))⟩
  map_add' uv wz:=by
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,smul_add]
    abel
  map_smul' r uv:=by
    apply Subtype.ext
    change (n+p)⁻¹ • radial A (r • uv.1.1)+(n+8-p)⁻¹ • wedgeRadial A (r • uv.2.1)=
      r • ((n+p)⁻¹ • radial A uv.1.1+(n+8-p)⁻¹ • wedgeRadial A uv.2.1)
    simp only [map_smul,smul_add,smul_smul]
    rw [mul_comm (n+p)⁻¹ r,mul_comm (n+8-p)⁻¹ r]

theorem first_retraction (n p:ℂ) (hp:n+p≠0) (hmn:n+8-p≠0)
    (uv:FirstPair A n p):firstMap A n p (firstSection A n p uv)=uv:=by
  rcases uv with ⟨u,v⟩
  apply Prod.ext <;>apply Subtype.ext
  · change exterior A ((n+p)⁻¹ • radial A u.1+(n+8-p)⁻¹ • wedgeRadial A v.1)=u.1
    rw [map_add,map_smul,map_smul,joint_d_radial A u.2,joint_d_wedge A v.2,smul_zero,add_zero,
      show n-1+(p+1)=n+p by ring,smul_smul,inv_mul_cancel₀ hp,one_smul]
  · change codiff A ((n+p)⁻¹ • radial A u.1+(n+8-p)⁻¹ • wedgeRadial A v.1)=v.1
    rw [map_add,map_smul,map_smul,joint_c_radial A u.2,joint_c_wedge A v.2,smul_zero,zero_add,
      show n-1+8-(p-1)=n+8-p by ring,smul_smul,inv_mul_cancel₀ hmn,one_smul]

def firstKernelEquiv (n p:ℂ):LinearMap.ker (firstMap A n p)≃ₗ[ℂ] closedCoclosed A n p where
  toFun T:=⟨T.1.1,by
    have E:firstMap A n p T.1=0:=T.2
    have Hd:exterior A T.1.1=0:=congrArg (fun uv:FirstPair A n p=>uv.1.1) E
    have Hc:codiff A T.1.1=0:=congrArg (fun uv:FirstPair A n p=>uv.2.1) E
    exact (closed_mem A _ _ _).mpr
      ⟨⟨((harmonic_mem A _ _ _).mp ((dcKernel_mem A _ _ _).mp T.1.2).1).1,Hd⟩,Hc⟩⟩
  invFun T:=⟨⟨T.1,(dcKernel_mem A _ _ _).mpr ⟨closed_harmonic A T.2,by
    rw [((closed_mem A _ _ _).mp T.2).2,map_zero]⟩⟩,by
      apply Prod.ext <;>apply Subtype.ext
      · exact ((closed_mem A _ _ _).mp T.2).1.2
      · exact ((closed_mem A _ _ _).mp T.2).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
def splitFirst (n p:ℂ) (hp:n+p≠0) (hmn:n+8-p≠0):
    dcKernel A n p≃ₗ[ℂ] (closedCoclosed A n p × FirstPair A n p):=
  (splitSection (firstMap A n p) (firstSection A n p) (first_retraction A n p hp hmn)).trans
    (LinearEquiv.prodCongr (firstKernelEquiv A n p) (LinearEquiv.refl ℂ _))

def harmonicFischer (m p:ℂ) (hm:m+4≠0) (hs:mixedScale m p≠0)
    (hp:m+2+p≠0) (hmn:m+2+8-p≠0):
    harmonic A (m+2) p≃ₗ[ℂ]
      ((closedCoclosed A (m+2) p × FirstPair A (m+2) p) × closedCoclosed A m p):=
  (splitDC A m p hm hs).trans
    (LinearEquiv.prodCongr (splitFirst A (m+2) p hp hmn) (LinearEquiv.refl ℂ _))
end D4FluxAmbientFormExactFirstOrderSplit
#print axioms AdS4CFT3.D4FluxAmbientFormExactFirstOrderSplit.first_retraction
#print axioms AdS4CFT3.D4FluxAmbientFormExactFirstOrderSplit.harmonicFischer
