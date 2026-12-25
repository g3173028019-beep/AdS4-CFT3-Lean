import AdS4CFT3.D4FluxActualSphericalThreeFormCurl
import AdS4CFT3.D4FluxAmbientMiddleFormHelicity

/-! # Actual 35-dimensional lowest spherical curl helicities

A constant ambient exterior 4-form has coefficient degree zero
and genuine exterior grade four. It is closed and coclosed.
Inject these actual ± Hodge eigenspaces into the homogeneous
polynomial-form complex, then apply the previously proved radial
restriction-and-curl construction. Each 35-dimensional constant
helicity space gives 35 independent, actual smooth S⁷ three-form
eigenfields with signed curl ±4 at the bottom. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientConstantFormModes
open D4FluxAmbientFormOscillator (Axis exterior codiff euler degree compose_apply)
open D4FluxAmbientFormGradeShift (degree_w)
open D4FluxActualAmbientExteriorForms (A P Form actual cov basis cA xP_apply pP_apply wA_apply left_tmul right_tmul)
open D4FluxActualAmbientHodgeStar (S exbasis cobasis fourForms hodge hodge_tmul hodgeA)
open D4FluxAmbientMiddleFormHelicity (epsilon eigenspace eigenspace_mem)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed closed_mem)
open D4FluxActualAmbientFormEvaluation (evaluate eval_tmul)
open D4FluxActualSphericalThreeFormCurl (field coneThree helicity actual_curl field_nonzero frequency angularCurl)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere)
open MvPolynomial TensorProduct
open scoped TensorProduct

def constant:A→ₗ[ℂ] Form where
  toFun a:=(1:P)⊗ₜ[ℂ]a
  map_add' a b:=TensorProduct.tmul_add _ _ _
  map_smul' r a:=by rw [TensorProduct.tmul_smul];rfl
theorem constant_inj:Function.Injective constant:=by
  intro a b H
  have E:=congrArg (evaluate (0:Axis→ℂ)) H
  simpa [constant,eval_tmul] using E
theorem constant_d (a:A):exterior actual (constant a)=0:=by
  simp [constant,exterior,compose_apply,actual,left_tmul,right_tmul,pP_apply]
theorem constant_c (a:A):codiff actual (constant a)=0:=by
  simp [constant,codiff,compose_apply,actual,left_tmul,right_tmul,pP_apply]
theorem constant_euler (a:A):euler actual (constant a)=0:=by
  simp [constant,euler,compose_apply,actual,left_tmul,pP_apply,xP_apply]
theorem constant_hodge (a:A):hodge (constant a)=constant (hodgeA a):=hodge_tmul _ _
theorem degree_one:degree actual (constant (1:A))=0:=by
  simp [degree,compose_apply,constant,actual,right_tmul,cA,
    CliffordAlgebra.contractLeft_one,wA_apply]

def word (l:List Axis):A:=(l.map cov).prod
theorem degree_word (l:List Axis):degree actual (constant (word l))=(l.length:ℂ) • constant (word l):=by
  induction l with
  | nil=>simp [word,degree_one]
  | cons a l IH=>
    have E:constant (word (a::l))=actual.w a (constant (word l)):=by
      simp [constant,word,actual,right_tmul,wA_apply]
    rw [E,degree_w,IH,map_smul,List.length_cons,Nat.cast_succ,add_smul,one_smul]

theorem degree_multi {n:ℕ} (f:Fin n→Axis):
    degree actual (constant (ExteriorAlgebra.ιMulti ℂ n (cobasis ∘ f)))=
      (n:ℂ) • constant (ExteriorAlgebra.ιMulti ℂ n (cobasis ∘ f)):=by
  let l:=List.ofFn f
  have E:ExteriorAlgebra.ιMulti ℂ n (cobasis ∘ f)=word l:=by
    rw [ExteriorAlgebra.ιMulti_apply]
    unfold word l
    rw [List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext i
    have H:cobasis (f i)=basis (f i):=by simp [cobasis,basis,Pi.basisFun_apply]
    change ExteriorAlgebra.ι ℂ (cobasis (f i))=cov (f i)
    rw [H]
    rfl
  rw [E]
  simpa [l] using degree_word l
theorem degree_basis (s:S):degree actual (constant (exbasis s))=(s.card:ℂ) • constant (exbasis s):=by
  have H:exbasis s=ExteriorAlgebra.ιMulti_family ℂ s.card cobasis (Set.powersetCard.prodEquiv.symm s).2:=ExteriorAlgebra.basis_apply cobasis s
  rw [H]
  exact degree_multi (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm s).2)
theorem degree_four (a:A) (h:a∈fourForms):degree actual (constant a)=(4:ℂ) • constant a:=by
  induction h using Submodule.span_induction with
  | mem a ha=>
    rcases ha with ⟨s,hs,rfl⟩
    rw [degree_basis,hs]
    rfl
  | zero=>simp
  | add a b _ _ ha hb=>simp [map_add,ha,hb,smul_add]
  | smul r a _ ha=>simp [map_smul,ha,smul_comm (r:ℂ)]
theorem constant_closed (a:A) (h:a∈fourForms):constant a∈closedCoclosed actual 0 4:=by
  apply (closed_mem actual _ _ _).mpr
  exact ⟨⟨⟨by rw [constant_euler,zero_smul],degree_four a h⟩,constant_d a⟩,constant_c a⟩

def mode (heavy:Bool):eigenspace heavy→ₗ[ℂ] (Sphere→A) where
  toFun u:=field (coneThree (constant u.1))
  map_add' u v:=by
    funext n
    simp [field,coneThree,map_add]
  map_smul' r u:=by
    funext n
    simp [field,coneThree,map_smul]
theorem mode_injective (heavy:Bool):Function.Injective (mode heavy):=by
  intro u v H
  have E:mode heavy (u-v)=0:=by rw [map_sub,H,sub_self]
  have Huv:((u-v:eigenspace heavy)).1∈fourForms:=((eigenspace_mem heavy _).mp (u-v).2).1
  by_contra N
  have hne:(u-v:eigenspace heavy)≠0:=sub_ne_zero.mpr N
  have H0:constant (u-v:eigenspace heavy).1≠0:=by
    intro Q
    apply hne
    apply Subtype.ext
    apply constant_inj
    rw [Q,show ((0:eigenspace heavy):A)=0 from rfl,map_zero]
  have Z:=field_nonzero (n:=0) (constant_closed _ Huv) H0
  exact Z E
theorem mode_curl (heavy:Bool) (u:eigenspace heavy) (n:Sphere):
    angularCurl (coneThree (constant u.1)) n=frequency 0 heavy • mode heavy u n:=by
  have H:=(eigenspace_mem heavy u.1).mp u.2
  apply actual_curl (constant_closed _ H.1) heavy _ n
  rw [constant_hodge,H.2,map_smul]
  rfl
theorem rank (heavy:Bool):Module.finrank ℂ (LinearMap.range (mode heavy))=35:=by
  rw [LinearMap.finrank_range_of_inj (mode_injective heavy),D4FluxAmbientMiddleFormHelicity.rank]
end D4FluxAmbientConstantFormModes
#print axioms AdS4CFT3.D4FluxAmbientConstantFormModes.rank
#print axioms AdS4CFT3.D4FluxAmbientConstantFormModes.mode_curl
