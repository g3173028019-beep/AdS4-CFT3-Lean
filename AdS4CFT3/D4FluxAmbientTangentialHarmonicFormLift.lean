import AdS4CFT3.D4FluxAmbientFormGradeShift

/-! # A true all-degree polynomial model of coexact ambient form harmonics

For a tangential harmonic homogeneous p-form, the ambient
codifferential vanishes (commute Laplacian with radial contraction).
Its exterior derivative is a closed and coclosed homogeneous
harmonic (p+1)-form of coefficient degree n−1. Cartan's formula
provides the inverse radial contraction divided by n+p. This
gives a linear equivalence of genuine polynomial mode spaces
before any spherical restriction, with the necessary zero-weight
exception explicit. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientTangentialHarmonicFormLift
open D4FluxAmbientFormOscillator D4FluxAmbientFormGradeShift
variable {V:Type*} [AddCommGroup V] [Module ℂ V] (A:Ops V)
def homogeneous (n p:ℂ):Submodule ℂ V:=
  LinearMap.ker (euler A-n • LinearMap.id)⊓LinearMap.ker (degree A-p • LinearMap.id)
theorem homogeneous_mem (n p:ℂ) (f:V):f∈homogeneous A n p↔
    euler A f=n • f∧degree A f=p • f:=by
  simp only [homogeneous,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
def tangentHarmonic (n p:ℂ):Submodule ℂ V:=
  (homogeneous A n p⊓LinearMap.ker (lap A))⊓LinearMap.ker (radial A)
def closedCoclosed (n p:ℂ):Submodule ℂ V:=
  (homogeneous A n p⊓LinearMap.ker (exterior A))⊓LinearMap.ker (codiff A)
theorem tangent_mem (n p:ℂ) (f:V):f∈tangentHarmonic A n p↔
    ((euler A f=n • f∧degree A f=p • f)∧lap A f=0)∧radial A f=0:=by
  simp only [tangentHarmonic,Submodule.mem_inf,homogeneous_mem,LinearMap.mem_ker]
theorem closed_mem (n p:ℂ) (f:V):f∈closedCoclosed A n p↔
    ((euler A f=n • f∧degree A f=p • f)∧exterior A f=0)∧codiff A f=0:=by
  simp only [closedCoclosed,Submodule.mem_inf,homogeneous_mem,LinearMap.mem_ker]

theorem coclosed_of_tangent {n p:ℂ} {f:V} (h:f∈tangentHarmonic A n p):
    codiff A f=0:=by
  have H:=(tangent_mem A n p f).mp h
  have E:=lap_radial A f
  rw [H.2,H.1.2,map_zero,map_zero,zero_add] at E
  exact (smul_eq_zero.mp E.symm).resolve_left (by norm_num)

theorem lap_of_closed {n p:ℂ} {f:V} (h:f∈closedCoclosed A n p):lap A f=0:=by
  have H:=(closed_mem A n p f).mp h
  rw [←d_c_lap A f,H.1.2,H.2,map_zero,map_zero,zero_add]
theorem exterior_mem {n p:ℂ} {f:V} (h:f∈tangentHarmonic A n p):
    exterior A f∈closedCoclosed A (n-1) (p+1):=by
  have H:=(tangent_mem A n p f).mp h
  apply (closed_mem A _ _ _).mpr
  refine ⟨⟨⟨?_,?_⟩,d_squared A f⟩,?_⟩
  · rw [euler_exterior A f,H.1.1.1,map_smul,sub_smul,one_smul]
  · rw [degree_exterior A f,H.1.1.2,map_smul,add_smul,one_smul]
  · have E:=d_c_lap A f
    rw [coclosed_of_tangent A h,map_zero,zero_add,H.1.2] at E
    exact E
theorem radial_mem {n p:ℂ} {f:V} (h:f∈closedCoclosed A (n-1) (p+1)):
    radial A f∈tangentHarmonic A n p:=by
  have H:=(closed_mem A _ _ f).mp h
  apply (tangent_mem A _ _ _).mpr
  refine ⟨⟨⟨?_,?_⟩,?_⟩,r_squared A f⟩
  · rw [euler_radial A f,H.1.1.1,map_smul,sub_smul,one_smul,sub_add_cancel]
  · rw [degree_radial A f,H.1.1.2,map_smul,add_smul,one_smul,add_sub_cancel_right]
  · rw [lap_radial A f,lap_of_closed A h,H.2,map_zero,smul_zero,zero_add]

theorem radial_exterior {n p:ℂ} {f:V} (h:f∈tangentHarmonic A n p):
    radial A (exterior A f)=(n+p) • f:=by
  have H:=(tangent_mem A n p f).mp h
  have E:=cartan A f
  rw [H.2,map_zero,zero_add,H.1.1.1,H.1.1.2,←add_smul] at E
  exact E
theorem exterior_radial {n p:ℂ} {f:V} (h:f∈closedCoclosed A (n-1) (p+1)):
    exterior A (radial A f)=(n+p) • f:=by
  have H:=(closed_mem A _ _ f).mp h
  have E:=cartan A f
  rw [H.1.2,map_zero,add_zero,H.1.1.1,H.1.1.2,←add_smul] at E
  simpa only [show n-1+(p+1)=n+p by ring] using E

def lift (n p:ℂ) (h:n+p≠0):tangentHarmonic A n p≃ₗ[ℂ] closedCoclosed A (n-1) (p+1) where
  toFun f:=⟨exterior A f.1,exterior_mem A f.2⟩
  invFun g:=⟨(n+p)⁻¹ • radial A g.1,(tangentHarmonic A n p).smul_mem _ (radial_mem A g.2)⟩
  left_inv f:=by
    apply Subtype.ext
    change (n+p)⁻¹ • radial A (exterior A f.1)=f.1
    rw [radial_exterior A f.2,smul_smul,inv_mul_cancel₀ h,one_smul]
  right_inv g:=by
    apply Subtype.ext
    change exterior A ((n+p)⁻¹ • radial A g.1)=g.1
    rw [map_smul,exterior_radial A g.2,smul_smul,inv_mul_cancel₀ h,one_smul]
  map_add' f g:=Subtype.ext (map_add _ _ _)
  map_smul' r f:=Subtype.ext (map_smul _ _ _)
end D4FluxAmbientTangentialHarmonicFormLift
#print axioms AdS4CFT3.D4FluxAmbientTangentialHarmonicFormLift.coclosed_of_tangent
#print axioms AdS4CFT3.D4FluxAmbientTangentialHarmonicFormLift.lift
