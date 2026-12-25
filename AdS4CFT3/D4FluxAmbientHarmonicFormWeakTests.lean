import AdS4CFT3.D4FluxActualFormRadialHarmonicDecomposition
import AdS4CFT3.D4FluxActualFormHarmonicRank
import AdS4CFT3.D4FluxAmbientHarmonicFormSpaces

/-! # Weak normal and exterior-derivative tests split into true harmonic layers

On the physical unit sphere, normal wedge tests and ambient
exterior-derivative tests of arbitrary polynomial forms reduce to
those of harmonic homogeneous polynomial forms. A radial-square
factor in a derivative contributes only another normal wedge
test; radial-square factors commute with normal wedging. For a
harmonic input T of degree n, its normal wedge has a unique
harmonic top correction
  X T − r² dT/[2(n+3)].
Its lower component is proportional to the already available
derivative test. Thus the actual weak test span decomposes into
scalar harmonic degree layers, the indispensable input for the
genuine L² projection argument. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientHarmonicFormWeakTests
open D4FluxAmbientFormOscillator (End degree euler exterior wedgeRadial lap compose_apply)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem derivative_harmonic)
open D4FluxAmbientDualRadialOscillator (radiusSquare radius_comm_w radius_comm_x d_radiusSquare
  lap_wedge_radial lap_radiusSquare euler_wedge_radial degree_wedge_radial euler_radiusSquare degree_radiusSquare)
open D4FluxActualFormRadialHarmonicDecomposition (gradeOnly gradeOnly_mem grade_span homogeneous_split)
open D4FluxActualFormHomogeneousShellRank (tensorBasis euler_basis degree_basis)
open D4FluxActualFormHarmonicRank (small_harmonic_eq)

theorem wedge_radius (T:Form):
    wedgeRadial actual (radiusSquare actual T)=radiusSquare actual (wedgeRadial actual T):=by
  simp only [wedgeRadial,compose_apply,map_sum,←radius_comm_w,←radius_comm_x]
theorem harmonic_wedge_top_euler {n p:ℂ} {T:Form} (h:T∈harmonic actual n p) :
    euler actual (wedgeRadial actual T-
      (1/(2*(n+3)):ℂ) • radiusSquare actual (exterior actual T))=
        (n+1) • (wedgeRadial actual T-(1/(2*(n+3)):ℂ) • radiusSquare actual (exterior actual T)):=by
  have H:=(harmonic_mem actual _ _ _).mp h
  have E:=((harmonic_mem actual _ _ _).mp (derivative_harmonic actual h)).1.1
  simp only [map_sub,map_smul,euler_wedge_radial,H.1.1,euler_radiusSquare,E]
  module
theorem harmonic_wedge_top_grade {n p:ℂ} {T:Form} (h:T∈harmonic actual n p):
    degree actual (wedgeRadial actual T-
      (1/(2*(n+3)):ℂ) • radiusSquare actual (exterior actual T))=
        (p+1) • (wedgeRadial actual T-(1/(2*(n+3)):ℂ) • radiusSquare actual (exterior actual T)):=by
  have H:=(harmonic_mem actual _ _ _).mp h
  have E:=((harmonic_mem actual _ _ _).mp (derivative_harmonic actual h)).1.2
  simp only [map_sub,map_smul,degree_wedge_radial,H.1.2,degree_radiusSquare,E]
  module
def wedgeTop (n:ℂ):End Form:=wedgeRadial actual-(1/(2*(n+3)):ℂ) • (radiusSquare actual).comp (exterior actual)
theorem wedgeTop_apply (n:ℂ) (T:Form):
    wedgeTop n T=wedgeRadial actual T-(1/(2*(n+3)):ℂ) • radiusSquare actual (exterior actual T):=rfl
theorem wedge_top_harmonic {n p:ℂ} {T:Form} (h:T∈harmonic actual n p) (hn:n+3≠0):
    wedgeTop n T∈harmonic actual (n+1) (p+1):=by
  have H:=(harmonic_mem actual _ _ _).mp h
  have E:=(harmonic_mem actual _ _ _).mp (derivative_harmonic actual h)
  apply (harmonic_mem actual _ _ _).mpr
  rw [wedgeTop_apply]
  refine ⟨⟨harmonic_wedge_top_euler h,harmonic_wedge_top_grade h⟩,?_⟩
  rw [map_sub,map_smul,lap_wedge_radial,H.2,map_zero,zero_add,
    lap_radiusSquare,E.2,map_zero,zero_add,E.1.1,smul_smul,←add_smul,smul_smul]
  rw [show (1/(2*(n+3)):ℂ)*(4*(n-1)+16)=2 by field_simp;ring,sub_self]

variable {W:Type*} [AddCommGroup W] [Module ℂ W] (r:Form→ₗ[ℂ] W)
def allTests (p:ℕ):Submodule ℂ W:=
  (gradeOnly p).map (r.comp (wedgeRadial actual)) ⊔ (gradeOnly p).map (r.comp (exterior actual))
def harmonicTests (p:ℕ):Submodule ℂ W:=
  ⨆n:ℕ,((harmonic actual (n:ℂ) (p:ℂ)).map (r.comp (wedgeRadial actual)) ⊔
    (harmonic actual (n:ℂ) (p:ℂ)).map (r.comp (exterior actual)))
theorem wedge_harmonic_test {n p:ℕ} {T:Form} (h:T∈harmonic actual (n:ℂ) (p:ℂ)):
    r (wedgeRadial actual T)∈harmonicTests r p:=by
  have E:r (wedgeRadial actual T)∈((harmonic actual (n:ℂ) (p:ℂ)).map (r.comp (wedgeRadial actual)) ⊔
    (harmonic actual (n:ℂ) (p:ℂ)).map (r.comp (exterior actual))):=by
    exact Submodule.mem_sup.mpr ⟨_,⟨T,h,rfl⟩,0,Submodule.zero_mem _,add_zero _⟩
  exact le_iSup (fun j:ℕ=>((harmonic actual (j:ℂ) (p:ℂ)).map (r.comp (wedgeRadial actual)) ⊔
    (harmonic actual (j:ℂ) (p:ℂ)).map (r.comp (exterior actual)))) n E
theorem derivative_harmonic_test {n p:ℕ} {T:Form} (h:T∈harmonic actual (n:ℂ) (p:ℂ)):
    r (exterior actual T)∈harmonicTests r p:=by
  have E:r (exterior actual T)∈((harmonic actual (n:ℂ) (p:ℂ)).map (r.comp (wedgeRadial actual)) ⊔
    (harmonic actual (n:ℂ) (p:ℂ)).map (r.comp (exterior actual))):=by
    exact Submodule.mem_sup.mpr ⟨0,Submodule.zero_mem _,_,⟨T,h,rfl⟩,zero_add _⟩
  exact le_iSup (fun j:ℕ=>((harmonic actual (j:ℂ) (p:ℂ)).map (r.comp (wedgeRadial actual)) ⊔
    (harmonic actual (j:ℂ) (p:ℂ)).map (r.comp (exterior actual)))) n E
theorem all_hom_tests (hr:∀T,r (radiusSquare actual T)=r T) (n p:ℕ) (T:Form)
    (h:T∈homogeneous actual (n:ℂ) (p:ℂ)):
    r (wedgeRadial actual T)∈harmonicTests r p ∧ r (exterior actual T)∈harmonicTests r p:=by
  induction n using Nat.strong_induction_on generalizing T with
  | ind n IH=>
    by_cases hn:n < 2
    · have H:T∈harmonic actual (n:ℂ) (p:ℂ):=by rwa [small_harmonic_eq _ _ hn]
      exact ⟨wedge_harmonic_test r H,derivative_harmonic_test r H⟩
    · obtain ⟨m,rfl⟩:∃m:ℕ,n=m+2:=⟨n-2,by omega⟩
      obtain ⟨H,hH,V,hV,HV⟩:=homogeneous_split h
      have K:=IH m (by omega) V hV
      constructor
      · rw [HV,map_add,map_add,wedge_radius,hr]
        exact (harmonicTests r p).add_mem (wedge_harmonic_test r hH) K.1
      · rw [HV,map_add,map_add,d_radiusSquare,map_add,hr,map_smul]
        exact (harmonicTests r p).add_mem (derivative_harmonic_test r hH)
          ((harmonicTests r p).add_mem K.2 ((harmonicTests r p).smul_mem _ K.1))
theorem tests_eq (hr:∀T,r (radiusSquare actual T)=r T) (p:ℕ):
    allTests r p=harmonicTests r p:=by
  apply le_antisymm
  · apply sup_le
    · rw [Submodule.map_le_iff_le_comap,grade_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change r (wedgeRadial actual (tensorBasis i))∈harmonicTests r p
      exact (all_hom_tests r hr i.1.degree p _ ((homogeneous_mem actual _ _ _).mpr
        ⟨euler_basis i,by rw [degree_basis,hi]⟩)).1
    · rw [Submodule.map_le_iff_le_comap,grade_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change r (exterior actual (tensorBasis i))∈harmonicTests r p
      exact (all_hom_tests r hr i.1.degree p _ ((homogeneous_mem actual _ _ _).mpr
        ⟨euler_basis i,by rw [degree_basis,hi]⟩)).2
  · apply iSup_le
    intro n
    apply sup_le
    · exact le_sup_of_le_left (Submodule.map_mono (fun T h=>(gradeOnly_mem _ _).mpr ((harmonic_mem actual _ _ _).mp h).1.2))
    · exact le_sup_of_le_right (Submodule.map_mono (fun T h=>(gradeOnly_mem _ _).mpr ((harmonic_mem actual _ _ _).mp h).1.2))

theorem top_wedge_is_test (hr:∀T,r (radiusSquare actual T)=r T)
    {n p:ℕ} {T:Form} (h:T∈harmonic actual (n:ℂ) (p:ℂ)):
    r (wedgeTop (n:ℂ) T)∈harmonicTests r p:=by
  rw [wedgeTop_apply,map_sub,map_smul,hr]
  exact (harmonicTests r p).sub_mem (wedge_harmonic_test r h)
    ((harmonicTests r p).smul_mem _ (derivative_harmonic_test r h))
end D4FluxAmbientHarmonicFormWeakTests
#print axioms AdS4CFT3.D4FluxAmbientHarmonicFormWeakTests.wedge_top_harmonic
#print axioms AdS4CFT3.D4FluxAmbientHarmonicFormWeakTests.tests_eq
