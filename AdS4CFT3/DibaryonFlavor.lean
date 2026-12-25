import AdS4CFT3.DibaryonSections
/-! Canonical flavor-equivariant open/closed pairing for the holomorphic
dibaryon multiplet. A dual moduli wavefunction acts on the *actual*
matrix-field determinant polynomial; the result is a boundary operator.
This is an explicit isomorphism, not a bare equality of multiplicities. -/
noncomputable section
namespace AdS4CFT3.DibaryonFlavor
open DibaryonDeterminant DibaryonSections MvPolynomial Module
open scoped BigOperators
abbrev H (N:ℕ):=homogeneousSubmodule (Fin 4) ℂ N
local instance (N:ℕ):Module.Finite ℂ (H N):=Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 4) ℂ N)
def atField {N:ℕ} (A:Fields N):H N:=⟨detPol A,degree A⟩
def test (N:ℕ):Module.Dual ℂ (H N)→ₗ[ℂ](Fields N→ℂ) where
  toFun l A:=l (atField A)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem range (N:ℕ):LinearMap.range (test N)=sector N:=by
  have le:sector N≤LinearMap.range (test N):=by
    apply Submodule.span_le.mpr;rintro x ⟨d,rfl⟩
    exact ⟨(lcoeff ℂ d.val).comp (H N).subtype,rfl⟩
  symm;apply Submodule.eq_of_le_of_finrank_le le
  calc finrank ℂ (LinearMap.range (test N)) ≤ finrank ℂ (Module.Dual ℂ (H N)):=LinearMap.finrank_range_le _
       _ = finrank ℂ (H N):=Subspace.dual_finrank_eq
       _ = finrank ℂ (sector N):=(ABJM.four_variable_homogeneous_rank N).trans (degeneracy N).symm
def restrict (N:ℕ):Module.Dual ℂ (H N)→ₗ[ℂ]sector N:=(test N).codRestrict _ (fun l=>by rw [←range];exact ⟨l,rfl⟩)
theorem onto (N:ℕ):Function.Surjective (restrict N):=by
  rintro ⟨g,h⟩;rw [←range] at h;obtain ⟨l,hl⟩:=h;exact ⟨l,Subtype.ext hl⟩
def pairing (N:ℕ):Module.Dual ℂ (H N)≃ₗ[ℂ]sector N:=by
  letI : Module.Finite ℂ (sector N):=by rw [←range];infer_instance
  have dim:finrank ℂ (Module.Dual ℂ (H N))=finrank ℂ (sector N):=Subspace.dual_finrank_eq.trans ((ABJM.four_variable_homogeneous_rank N).trans (degeneracy N).symm)
  exact LinearEquiv.ofBijective (restrict N) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).2 (onto N),onto N⟩
def dictionary (N:ℕ):Module.Dual ℂ (sectionSpace N)≃ₗ[ℂ]sector N:=((equivalence N).dualMap).trans (pairing N)
abbrev Flavor:=Matrix (Fin 4) (Fin 4) ℂ
def mix {N:ℕ} (U:Flavor) (A:Fields N):Fields N:=fun i=>∑j,U i j • A j
def pol (U:Flavor) (p:Fin 4→ℂ):Fin 4→ℂ:=fun j=>∑i,U i j*p i
def sub (U:Flavor):R→ₐ[ℂ] R:=aeval (fun j=>∑i,C (U i j)*X i)
theorem polarized {N:ℕ} (U:Flavor) (A:Fields N) (p:Fin 4→ℂ):
    matrixAt (mix U A) p=matrixAt A (pol U p):=by
  ext a b;simp only [matrixAt,mix,pol,Matrix.sum_apply,Finset.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
theorem eval_sub (U:Flavor) (p:Fin 4→ℂ) (v:R):
    eval p (sub U v)=eval (pol U p) v:=by
  change aeval p (aeval _ v)=aeval (pol U p) v
  rw [comp_aeval_apply];simp only [map_sum,map_mul,aeval_C,aeval_X];rfl
theorem shifted {N:ℕ} (U:Flavor) (A:Fields N):detPol (mix U A)=sub U (detPol A):=by
  apply MvPolynomial.funext;intro p;rw [eval_sub,evaluate,evaluate,polarized]
theorem stable {N:ℕ} (U:Flavor) (v:H N):(sub U v.val).IsHomogeneous N:=by
  simpa only [sub,one_mul] using v.property.aeval (fun j=>∑i,C (U i j)*X i) (n:=1) (fun j=>IsHomogeneous.sum _ _ _ (fun i _=>isHomogeneous_C_mul_X (U i j) i))
def onPol (N:ℕ) (U:Flavor):H N→ₗ[ℂ]H N:=((sub U).toLinearMap.comp (H N).subtype).codRestrict _ (stable U)
theorem covariance {N:ℕ} (U:Flavor) (l:Module.Dual ℂ (H N)) (A:Fields N):
    (pairing N (l.comp (onPol N U))).val A=(pairing N l).val (mix U A):=by
  change l (onPol N U (atField A))=l (atField (mix U A));apply congrArg l;apply Subtype.ext;exact (shifted U A).symm
/-- Equivariance on the genuine analytic wavefunctions, with the flavor
action acting on polarization arguments. The resulting comparison is
contragredient: evaluation pairs wavefunctions with dual states. -/
def onSections (N:ℕ) (U:Flavor):sectionSpace N→ₗ[ℂ]sectionSpace N:=(equivalence N).toLinearMap.comp ((onPol N U).comp (equivalence N).symm.toLinearMap)
theorem dictionary_equivariant {N:ℕ} (U:Flavor) (L:Module.Dual ℂ (sectionSpace N)) (A:Fields N):
    (dictionary N (L.comp (onSections N U))).val A=(dictionary N L).val (mix U A):=by
  change L (onSections N U (equivalence N (atField A)))=L (equivalence N (atField (mix U A)))
  simp only [onSections,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply];apply congrArg L;apply congrArg (equivalence N);apply Subtype.ext;exact (shifted U A).symm
end AdS4CFT3.DibaryonFlavor
#print axioms AdS4CFT3.DibaryonFlavor.dictionary
#print axioms AdS4CFT3.DibaryonFlavor.dictionary_equivariant
