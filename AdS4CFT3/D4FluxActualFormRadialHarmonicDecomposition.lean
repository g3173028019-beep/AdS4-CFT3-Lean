import AdS4CFT3.D4FluxActualFormLaplacianSurjectivity

/-! # Genuine harmonic decomposition of all exterior-graded polynomial forms

The constructive radius-power Laplace preimage provides a
preimage divisible by the scalar radius square. Subtracting it
from a homogeneous source leaves a harmonic form, all in the
same exterior grade. Induction gives actual harmonic
representatives for every homogeneous polynomial modulo radius²=1.
The actual tensor monomial basis then extends the result to every
polynomial of the chosen form grade. The final linear restriction
principle applies to any restriction respecting the true unit
radius relation, including the genuine round sphere evaluation. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormRadialHarmonicDecomposition
open D4FluxAmbientFormOscillator (degree euler lap)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxAmbientDualRadialOscillator (radiusSquare)
open D4FluxActualFormLaplacianSurjectivity (power_preimage_radius lap_lower radius_hom lap_zero_small)
open D4FluxAmbientRadiusPowerLaplacian (radiusPower radius_zero)
open D4FluxActualFormHomogeneousShellRank (Index tensorBasis degree_coeff euler_basis degree_basis)

theorem homogeneous_split {n p:ℕ} {T:Form} (h:T∈homogeneous actual ((n+2:ℕ):ℂ) (p:ℂ)):
    ∃H∈harmonic actual ((n+2:ℕ):ℂ) (p:ℂ),∃V∈homogeneous actual (n:ℂ) (p:ℂ),
      T=H+radiusSquare actual V:=by
  have hL:lap actual T∈homogeneous actual (n:ℂ) (p:ℂ):=by
    have E:=lap_lower h
    push_cast at E
    simpa using E
  obtain ⟨V,hV,EV⟩:=power_preimage_radius n p (lap actual T) hL 0
  have E:lap actual (radiusSquare actual V)=lap actual T:=EV
  have hR:radiusSquare actual V∈homogeneous actual ((n+2:ℕ):ℂ) (p:ℂ):=by
    have Q:=radius_hom hV 1
    simpa [radiusPower,Nat.cast_add] using Q
  refine ⟨T-radiusSquare actual V,?_,V,hV,by rw [sub_add_cancel]⟩
  apply (harmonic_mem actual _ _ _).mpr
  refine ⟨(homogeneous_mem actual _ _ _).mp ((homogeneous actual _ _).sub_mem h hR),?_⟩
  rw [map_sub,E,sub_self]

variable {W:Type*} [AddCommGroup W] [Module ℂ W]
def harmonicRestrictions (r:Form→ₗ[ℂ] W) (p:ℕ):Submodule ℂ W:=
  ⨆n:ℕ,(harmonic actual (n:ℂ) (p:ℂ)).map r
theorem harmonic_image_mem (r:Form→ₗ[ℂ] W) {n p:ℕ} {T:Form}
    (h:T∈harmonic actual (n:ℂ) (p:ℂ)):r T∈harmonicRestrictions r p:=
  le_iSup (fun n:ℕ=>(harmonic actual (n:ℂ) (p:ℂ)).map r) n ⟨T,h,rfl⟩
theorem homogeneous_restriction (r:Form→ₗ[ℂ] W) (hr:∀T,r (radiusSquare actual T)=r T)
    (n p:ℕ) (T:Form) (h:T∈homogeneous actual (n:ℂ) (p:ℂ)):r T∈harmonicRestrictions r p:=by
  induction n using Nat.strong_induction_on generalizing T with
  | ind n IH=>
    by_cases hn:n < 2
    · exact harmonic_image_mem r ((harmonic_mem actual _ _ _).mpr
        ⟨(homogeneous_mem actual _ _ _).mp h,lap_zero_small hn h⟩)
    · obtain ⟨m,rfl⟩:∃m:ℕ,n=m+2:=⟨n-2,by omega⟩
      obtain ⟨H,hH,V,hV,HV⟩:=homogeneous_split h
      rw [HV,map_add,hr]
      exact (harmonicRestrictions r p).add_mem (harmonic_image_mem r hH) (IH m (by omega) V hV)

def gradeOnly (p:ℕ):Submodule ℂ Form:=LinearMap.ker (degree actual-(p:ℂ) • LinearMap.id)
theorem gradeOnly_mem (p:ℕ) (T:Form):T∈gradeOnly p↔degree actual T=(p:ℂ) • T:=by
  simp [gradeOnly,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
theorem grade_span (p:ℕ):gradeOnly p=Submodule.span ℂ (tensorBasis '' {i:Index|i.2.card=p}):=by
  apply le_antisymm
  · intro T h
    apply tensorBasis.mem_span_image.mpr
    intro i hi
    have H:=congrArg (fun x:Form=>tensorBasis.repr x i) ((gradeOnly_mem _ _).mp h)
    change tensorBasis.repr (degree actual T) i=tensorBasis.repr ((p:ℂ) • T) i at H
    rw [degree_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul] at H
    exact_mod_cast (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) H)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (gradeOnly_mem _ _).mpr (by rw [degree_basis,hi])
theorem all_polynomial_restrictions (r:Form→ₗ[ℂ] W) (hr:∀T,r (radiusSquare actual T)=r T)
    (p:ℕ) {T:Form} (h:degree actual T=(p:ℂ) • T):r T∈harmonicRestrictions r p:=by
  have H:gradeOnly p≤(harmonicRestrictions r p).comap r:=by
    rw [grade_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change r (tensorBasis i)∈harmonicRestrictions r p
    apply homogeneous_restriction r hr i.1.degree p
    exact (homogeneous_mem actual _ _ _).mpr ⟨euler_basis i,by rw [degree_basis,hi]⟩
  exact H ((gradeOnly_mem _ _).mpr h)
end D4FluxActualFormRadialHarmonicDecomposition
#print axioms AdS4CFT3.D4FluxActualFormRadialHarmonicDecomposition.homogeneous_split
#print axioms AdS4CFT3.D4FluxActualFormRadialHarmonicDecomposition.all_polynomial_restrictions
