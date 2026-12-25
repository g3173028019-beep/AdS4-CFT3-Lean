import AdS4CFT3.D4FluxActualNullFormBasisCharge
import AdS4CFT3.D4FluxActualFormHomogeneousShellRank
import AdS4CFT3.D4FluxRaritaActualEulerHomogeneity

/-! # Exact actual polynomial, exterior and Hopf-graded shells

The genuine null tensor basis is simultaneously diagonal under
coefficient Euler degree, actual exterior number and total
Hopf charge. Thus every actual homogeneous charged exterior
form has precisely the corresponding support in this basis.
Its finite dimension is the exact labelled monomial/exterior
count, with both polynomial and covector charges included.
The canonical charge projection onto a character is the true
linear basis filter; it will commute with every differential
operator which intertwines the total geometric generator. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualNullFormGradedShell
open D4FluxAmbientFormOscillator (Axis End degree euler compose_apply)
open D4FluxAmbientFormGradeShift (degree_w)
open D4FluxActualAmbientExteriorForms (P A Form actual left_tmul right_tmul pP_apply xP_apply cA)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualNullCoframeTransform (nullX nullify weight plane positive polynomialTransform nullTensorBasis nullTensor_apply nullExbasis
  evenAxis oddAxis)
open D4FluxActualNullFormBasisCharge (tensorWeight null_basis_charge covector null_exterior_word null_covector_apply)
open D4FluxActualHopfNullFormCreation (nullOp null_apply)
open D4FluxActualFormHopfGenerator (charge charge_mem generator)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler homogeneous_iff)
open D4FluxActualFormHomogeneousShellRank (ExDegree homogeneous_finite)
open MvPolynomial
open scoped TensorProduct
abbrev Index:=(Axis→₀ℕ)×S

theorem nullX_hom (i:Axis):(nullX i).IsHomogeneous 1:=by
  unfold nullX nullify
  rw [MvPolynomial.smul_eq_C_mul]
  exact (isHomogeneous_X _ _).add ((isHomogeneous_X _ _).C_mul _)
theorem transformed_hom {p:P} {n:ℕ} (h:p.IsHomogeneous n):(polynomialTransform p).IsHomogeneous n:=by
  have H:=h.eval₂ (MvPolynomial.C : ℂ→+* P) nullX
    (fun r=>isHomogeneous_C _ _) nullX_hom
  change (eval₂ C nullX p).IsHomogeneous n
  simpa only [one_mul] using H
theorem euler_tmul (p:P) (a:A):euler actual (p⊗ₜ[ℂ]a)=scalarEuler p⊗ₜ[ℂ]a:=by
  simp only [euler,compose_apply,actual,left_tmul,xP_apply,pP_apply,scalarEuler,TensorProduct.sum_tmul]
theorem null_euler_basis (i:Index):euler actual (nullTensorBasis i)=(i.1.degree:ℂ) • nullTensorBasis i:=by
  rcases i with ⟨e,s⟩
  rw [nullTensor_apply,euler_tmul]
  have H:(polynomialTransform (monomial e 1)).IsHomogeneous e.degree:=
    transformed_hom (isHomogeneous_monomial (d:=e) (1:ℂ) rfl)
  rw [(homogeneous_iff _ _).mpr H,TensorProduct.smul_tmul']
theorem degree_null_w (i:Axis) (T:Form):
    degree actual (nullOp actual.w (plane i) (positive i) T)=
      nullOp actual.w (plane i) (positive i) (degree actual T)+
      nullOp actual.w (plane i) (positive i) T:=by
  simp only [null_apply,map_add,map_smul,degree_w,smul_add]
  abel
theorem degree_word (p:P) (l:List Axis):
    degree actual (p⊗ₜ[ℂ](l.map covector).prod)=(l.length:ℂ) • (p⊗ₜ[ℂ](l.map covector).prod):=by
  induction l with
  | nil=>simp [degree,compose_apply,actual,right_tmul,cA,CliffordAlgebra.contractLeft_one]
  | cons i l IH=>
    change degree actual (p⊗ₜ[ℂ](covector i*(l.map covector).prod))=_
    rw [←null_covector_apply,degree_null_w,IH,map_smul,null_covector_apply,List.length_cons,Nat.cast_succ,
      add_smul,one_smul]
    rfl
theorem null_degree_basis (i:Index):degree actual (nullTensorBasis i)=(i.2.card:ℂ) • nullTensorBasis i:=by
  rcases i with ⟨e,s⟩
  rw [nullTensor_apply,null_exterior_word,degree_word,Finset.length_sort]
theorem null_generator_basis (i:Index):generator (nullTensorBasis i)=(Complex.I*(tensorWeight i.1 i.2:ℂ)) • nullTensorBasis i:=
  (charge_mem _ _).mp (null_basis_charge i.1 i.2)

theorem diagCoeff (L:End Form) (w:Index→ℂ) (H:∀i,L (nullTensorBasis i)=w i • nullTensorBasis i)
    (T:Form) (i:Index):nullTensorBasis.repr (L T) i=w i*nullTensorBasis.repr T i:=by
  have E:(nullTensorBasis.coord i).comp L=w i • nullTensorBasis.coord i:=by
    apply nullTensorBasis.ext
    intro j
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,H,map_smul,Module.Basis.coord_apply,
      Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
    split_ifs with h
    · subst j;rfl
    · simp
  exact DFunLike.congr_fun E T
theorem coeff_euler (T:Form) (i:Index):
    nullTensorBasis.repr (euler actual T) i=(i.1.degree:ℂ)*nullTensorBasis.repr T i:=
  diagCoeff _ _ null_euler_basis T i
theorem coeff_number (T:Form) (i:Index):
    nullTensorBasis.repr (degree actual T) i=(i.2.card:ℂ)*nullTensorBasis.repr T i:=
  diagCoeff _ _ null_degree_basis T i
theorem coeff_generator (T:Form) (i:Index):
    nullTensorBasis.repr (generator T) i=(Complex.I*(tensorWeight i.1 i.2:ℂ))*nullTensorBasis.repr T i:=
  diagCoeff _ _ null_generator_basis T i

def labels (n p:ℕ) (q:ℤ):Set Index:={i|i.1.degree=n∧i.2.card=p∧tensorWeight i.1 i.2=q}
def shell (n p:ℕ) (q:ℤ):Submodule ℂ Form:=homogeneous actual (n:ℂ) (p:ℂ) ⊓ charge q
theorem shell_mem (n p:ℕ) (q:ℤ) (T:Form):T∈shell n p q↔
    (euler actual T=(n:ℂ) • T∧degree actual T=(p:ℂ) • T)∧generator T=(Complex.I*(q:ℂ)) • T:=by
  simp [shell,homogeneous_mem,charge_mem]
theorem shell_eq_span (n p:ℕ) (q:ℤ):shell n p q=Submodule.span ℂ (nullTensorBasis '' labels n p q):=by
  apply le_antisymm
  · intro T hT
    have H:=(shell_mem _ _ _ _).mp hT
    apply nullTensorBasis.mem_span_image.mpr
    intro i hi
    have hn:nullTensorBasis.repr T i≠0:=Finsupp.mem_support_iff.mp hi
    have E:=congrArg (fun x:Form=>nullTensorBasis.repr x i) H.1.1
    have F:=congrArg (fun x:Form=>nullTensorBasis.repr x i) H.1.2
    have Q:=congrArg (fun x:Form=>nullTensorBasis.repr x i) H.2
    change nullTensorBasis.repr (euler actual T) i=nullTensorBasis.repr ((n:ℂ) • T) i at E
    change nullTensorBasis.repr (degree actual T) i=nullTensorBasis.repr ((p:ℂ) • T) i at F
    change nullTensorBasis.repr (generator T) i=nullTensorBasis.repr ((Complex.I*(q:ℂ)) • T) i at Q
    rw [coeff_euler,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
    rw [coeff_number,map_smul,Finsupp.smul_apply,smul_eq_mul] at F
    rw [coeff_generator,map_smul,Finsupp.smul_apply,smul_eq_mul] at Q
    exact ⟨by exact_mod_cast (mul_right_cancel₀ hn E),
      by exact_mod_cast (mul_right_cancel₀ hn F),
      by exact_mod_cast (mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hn Q))⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply (shell_mem _ _ _ _).mpr
    exact ⟨⟨by rw [null_euler_basis,hi.1],by rw [null_degree_basis,hi.2.1]⟩,
      by rw [null_generator_basis,hi.2.2]⟩
abbrev ShellLabel (n p:ℕ) (q:ℤ):={i:ExDegree n×Set.powersetCard Axis p//tensorWeight i.1.1 i.2.1=q}
def labelEmbed {n p:ℕ} {q:ℤ}:ShellLabel n p q→Index:=fun i=>(i.1.1.1,i.1.2.1)
theorem labelEmbed_inj {n p:ℕ} {q:ℤ}:Function.Injective (labelEmbed (n:=n) (p:=p) (q:=q)):=by
  intro a b H
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg Prod.fst H)) (Subtype.ext (congrArg Prod.snd H))
theorem label_range (n p:ℕ) (q:ℤ):nullTensorBasis '' labels n p q=
    Set.range (nullTensorBasis ∘ labelEmbed (n:=n) (p:=p) (q:=q)):=by
  ext T
  constructor
  · rintro ⟨⟨e,s⟩,h,rfl⟩
    exact ⟨⟨(⟨e,h.1⟩,⟨s,h.2.1⟩),h.2.2⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨labelEmbed i,⟨i.1.1.2,i.1.2.2,i.2⟩,rfl⟩
theorem shell_rank (n p:ℕ) (q:ℤ):Module.finrank ℂ (shell n p q)=Fintype.card (ShellLabel n p q):=by
  rw [shell_eq_span,label_range,finrank_span_eq_card (nullTensorBasis.linearIndependent.comp _ labelEmbed_inj)]
instance shell_finite (n p:ℕ) (q:ℤ):Module.Finite ℂ (shell n p q):=by
  rw [shell_eq_span,label_range]
  exact (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range _))
end D4FluxActualNullFormGradedShell
#print axioms AdS4CFT3.D4FluxActualNullFormGradedShell.shell_eq_span
#print axioms AdS4CFT3.D4FluxActualNullFormGradedShell.shell_rank
