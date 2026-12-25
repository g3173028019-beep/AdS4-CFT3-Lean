import AdS4CFT3.D4FluxAmbientMixedHarmonicLift

/-! # Exact mixed-image splitting of actual harmonic polynomial forms

A harmonic form's double image dδ is joint closed+coclosed.
The harmonic radial-square corrected lifting above is a genuine
linear section of this map (when its explicit Cartan coefficient
is nonzero). Thus the entire harmonic form space splits into
its dδ-kernel plus the joint harmonic degree-two-lower kernel.
This is an actual linear equivalence, not a rank calculation
conditional on the existence of a section. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientFormExactDCSplit
open D4FluxAmbientFormOscillator D4FluxAmbientTangentialHarmonicFormLift
open D4FluxAmbientHarmonicFormSpaces D4FluxAmbientMixedHarmonicLift

section SplitLinear
variable {U W:Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
/-- A specified linear section gives an explicit split-kernel
equivalence with an exact computational inverse. -/
def splitSection (f:U→ₗ[ℂ] W) (s:W→ₗ[ℂ] U) (H:∀w,f (s w)=w):
    U≃ₗ[ℂ] (LinearMap.ker f × W) where
  toFun u:=(⟨u-s (f u),by rw [LinearMap.mem_ker,map_sub,H,sub_self]⟩,f u)
  invFun uw:=uw.1.1+s uw.2
  left_inv u:=by simp
  right_inv uw:=by
    rcases uw with ⟨u,w⟩
    have H0:f u.1=0:=u.2
    apply Prod.ext
    · apply Subtype.ext
      change u.1+s w-s (f (u.1+s w))=u.1
      rw [map_add,H0,H,zero_add,add_sub_cancel_right]
    · change f (u.1+s w)=w
      rw [map_add,H0,H,zero_add]
  map_add' u v:=by
    apply Prod.ext
    · apply Subtype.ext
      change u+v-s (f (u+v))=(u-s (f u))+(v-s (f v))
      rw [map_add,map_add]
      abel
    · exact map_add _ _ _
  map_smul' r u:=by
    apply Prod.ext
    · apply Subtype.ext
      change r • u-s (f (r • u))=r • (u-s (f u))
      rw [map_smul,map_smul,smul_sub]
    · exact map_smul _ _ _
end SplitLinear

variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)

/-- Harmonic kernel of the true double differential dδ. -/
def dcKernel (n p:ℂ):Submodule ℂ V:=
  harmonic A n p ⊓ LinearMap.ker ((exterior A).comp (codiff A))
theorem dcKernel_mem (n p:ℂ) (f:V):f∈dcKernel A n p↔
    f∈harmonic A n p∧exterior A (codiff A f)=0:=by
  simp [dcKernel,LinearMap.mem_ker,LinearMap.comp_apply]

def dcMap (m p:ℂ):harmonic A (m+2) p→ₗ[ℂ] closedCoclosed A m p where
  toFun T:=⟨exterior A (codiff A T.1),by
    simpa using dc_closed A T.2⟩
  map_add' T U:=Subtype.ext (by simp [map_add])
  map_smul' r T:=Subtype.ext (by simp [map_smul])
def dcSection (m p:ℂ) (hm:m+4≠0):closedCoclosed A m p→ₗ[ℂ] harmonic A (m+2) p where
  toFun T:=⟨(mixedScale m p)⁻¹ • mixed A m p T.1,
    (harmonic A (m+2) p).smul_mem _ (mixed_harmonic A T.2 hm)⟩
  map_add' T U:=Subtype.ext (by simp [map_add,smul_add])
  map_smul' r T:=by
    apply Subtype.ext
    change (mixedScale m p)⁻¹ • mixed A m p (r • T.1)=r • ((mixedScale m p)⁻¹ • mixed A m p T.1)
    rw [map_smul,smul_comm]
theorem dc_retraction (m p:ℂ) (hm:m+4≠0) (hs:mixedScale m p≠0)
    (T:closedCoclosed A m p):dcMap A m p (dcSection A m p hm T)=T:=by
  apply Subtype.ext
  change exterior A (codiff A ((mixedScale m p)⁻¹ • mixed A m p T.1))=T.1
  rw [map_smul,map_smul,dc_mixed A T.2,smul_smul,inv_mul_cancel₀ hs,one_smul]

def dcKernelEquiv (m p:ℂ):LinearMap.ker (dcMap A m p)≃ₗ[ℂ] dcKernel A (m+2) p where
  toFun T:=⟨T.1.1,(dcKernel_mem A _ _ _).mpr ⟨T.1.2,by
    have E:dcMap A m p T.1=0:=T.2
    exact congrArg Subtype.val E⟩⟩
  invFun T:=⟨⟨T.1,((dcKernel_mem A _ _ _).mp T.2).1⟩,by
    apply Subtype.ext
    exact ((dcKernel_mem A _ _ _).mp T.2).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' r T:=Subtype.ext rfl
def splitDC (m p:ℂ) (hm:m+4≠0) (hs:mixedScale m p≠0):
    harmonic A (m+2) p≃ₗ[ℂ] (dcKernel A (m+2) p × closedCoclosed A m p):=
  (splitSection (dcMap A m p) (dcSection A m p hm) (dc_retraction A m p hm hs)).trans
    (LinearEquiv.prodCongr (dcKernelEquiv A m p) (LinearEquiv.refl ℂ _))
end D4FluxAmbientFormExactDCSplit
#print axioms AdS4CFT3.D4FluxAmbientFormExactDCSplit.splitDC
