import AdS4CFT3.D4FluxActualFormCartanProjection
import AdS4CFT3.D4FluxActualCartanScalarShellCount

/-! # Exact homogeneous exterior-form shell ranks at four independent charges

The actual null monomial/exterior basis diagonalizes degree,
exterior number and all four geometric generators. The
true joint shell is the span of actual basis tensors
with exactly those labels. Fixing an actual exterior
subset shifts the scalar orbital weight by that subset's
four-vector. The true dimension is therefore the
finite sum of independently counted scalar monomial
shell multiplicities over all grade-p exterior subsets.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanShellRank
open D4FluxActualFormCartanGenerator (formCartan formCartan_mem)
open D4FluxActualFormCartanBasis (formWeightVector formPlaneWeight exteriorPlaneWeight true_form_basis_Cartan)
open D4FluxActualFormCartanProjection (true_Cartan_support)
open D4FluxActualCartanScalarShellCount (TorusLabel true_orbital_shell_count admissible)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualNullScalarCartanProjection (orbitWeight)
open D4FluxActualNullFormGradedShell (Index coeff_euler coeff_number null_euler_basis null_degree_basis)
open D4FluxActualFormHomogeneousShellRank (ExDegree)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxAmbientFormOscillator (Axis euler degree)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def formCartanShell (n p:ℕ) (q:Fin 4→ℤ):Submodule ℂ Form:=
  homogeneous actual (n:ℂ) (p:ℂ)⊓formCartan q

def jointLabels (n p:ℕ) (q:Fin 4→ℤ):Set Index:=
  {i|i.1.degree=n∧i.2.card=p∧formWeightVector i.1 i.2=q}

theorem true_form_shell_span (n p:ℕ) (q:Fin 4→ℤ):
    formCartanShell n p q=Submodule.span ℂ (nullTensorBasis '' jointLabels n p q):=by
  apply le_antisymm
  · intro T H
    have A:=(homogeneous_mem actual _ _ _).mp H.1
    apply nullTensorBasis.mem_span_image.mpr
    intro i hi
    have N:nullTensorBasis.repr T i≠0:=Finsupp.mem_support_iff.mp hi
    have E:=congrArg (fun x:Form=>nullTensorBasis.repr x i) A.1
    have W:=congrArg (fun x:Form=>nullTensorBasis.repr x i) A.2
    rw [coeff_euler,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
    rw [coeff_number,map_smul,Finsupp.smul_apply,smul_eq_mul] at W
    exact ⟨by exact_mod_cast (mul_right_cancel₀ N E),by exact_mod_cast (mul_right_cancel₀ N W),true_Cartan_support H.2 N⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,I,rfl⟩
    refine ⟨(homogeneous_mem actual _ _ _).mpr ⟨by rw [null_euler_basis,I.1],by rw [null_degree_basis,I.2.1]⟩,?_⟩
    rw [←I.2.2]
    exact true_form_basis_Cartan i.1 i.2

abbrev CartanFormLabel (n p:ℕ) (q:Fin 4→ℤ):=
  {i:ExDegree n×Set.powersetCard Axis p//formWeightVector i.1.val i.2.val=q}
instance (n p:ℕ) (q:Fin 4→ℤ):Fintype (CartanFormLabel n p q):=Fintype.ofFinite _

def labelEmbed (n p:ℕ) (q:Fin 4→ℤ) (i:CartanFormLabel n p q):Index:=(i.val.1.val,i.val.2.val)
theorem labelEmbed_inj (n p:ℕ) (q:Fin 4→ℤ):Function.Injective (labelEmbed n p q):=by
  intro u v E
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg Prod.fst E)) (Subtype.ext (congrArg Prod.snd E))

theorem label_range (n p:ℕ) (q:Fin 4→ℤ):
    nullTensorBasis '' jointLabels n p q=Set.range (nullTensorBasis ∘ labelEmbed n p q):=by
  ext T
  constructor
  · rintro ⟨⟨e,s⟩,H,rfl⟩
    exact ⟨⟨(⟨e,H.1⟩,⟨s,H.2.1⟩),H.2.2⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨labelEmbed n p q i,⟨i.val.1.2,i.val.2.2,i.2⟩,rfl⟩

theorem true_form_shell_rank_card (n p:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (formCartanShell n p q)=Fintype.card (CartanFormLabel n p q):=by
  rw [true_form_shell_span,label_range,finrank_span_eq_card (nullTensorBasis.linearIndependent.comp _ (labelEmbed_inj n p q))]

instance form_cartan_shell_finite (n p:ℕ) (q:Fin 4→ℤ):Module.Finite ℂ (formCartanShell n p q):=by
  rw [true_form_shell_span,label_range]
  exact (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range _))

def exteriorShift (q:Fin 4→ℤ) (s:S):Fin 4→ℤ:=fun a=>q a-exteriorPlaneWeight a s

theorem form_label_iff (q:Fin 4→ℤ) (e:Axis→₀ℕ) (s:S):
    formWeightVector e s=q↔orbitWeight e=exteriorShift q s:=by
  constructor
  · intro H
    funext a
    have W:=congrFun H a
    change orbitWeight e a+exteriorPlaneWeight a s=q a at W
    change orbitWeight e a=q a-exteriorPlaneWeight a s
    omega
  · intro H
    funext a
    have W:=congrFun H a
    change orbitWeight e a=q a-exteriorPlaneWeight a s at W
    change orbitWeight e a+exteriorPlaneWeight a s=q a
    omega

def exterior_label_equiv (n p:ℕ) (q:Fin 4→ℤ):
    CartanFormLabel n p q≃Σs:Set.powersetCard Axis p,TorusLabel n (exteriorShift q s.val) where
  toFun x:=⟨x.val.2,⟨x.val.1,(form_label_iff q _ _).mp x.2⟩⟩
  invFun x:=⟨(x.2.val,x.1),(form_label_iff q _ _).mpr x.2.2⟩
  left_inv x:=Subtype.ext rfl
  right_inv x:=by rcases x with ⟨s,e⟩;rfl

def formShellMultiplicity (n p:ℕ) (q:Fin 4→ℤ):ℕ:=
  ∑s:Set.powersetCard Axis p,
    if admissible n (exteriorShift q s.val) then ((n-absWeight (exteriorShift q s.val))/2+3).choose 3 else 0

theorem exact_form_cartan_shell_rank (n p:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (formCartanShell n p q)=formShellMultiplicity n p q:=by
  rw [true_form_shell_rank_card,Fintype.card_congr (exterior_label_equiv n p q),Fintype.card_sigma,formShellMultiplicity]
  apply Finset.sum_congr rfl
  intro s _
  exact true_orbital_shell_count n (exteriorShift q s.val)

end D4FluxActualFormCartanShellRank
#print axioms AdS4CFT3.D4FluxActualFormCartanShellRank.exact_form_cartan_shell_rank
