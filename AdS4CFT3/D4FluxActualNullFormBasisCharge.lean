import AdS4CFT3.D4FluxActualNullCoframeTransform
import AdS4CFT3.D4FluxActualHopfNullFormCreation
import AdS4CFT3.D4FluxActualExteriorBasisCreation

/-! # The genuine ambient null tensor basis carries the full Hopf character

The actual null coordinate and null covector multiplication
operators each shift charge by the corresponding ±1.
Starting from the true scalar/exterior vacuum, apply the
ordered null covectors and the powers of all null coordinates.
The resulting vectors are exactly the true transformed
monomial⊗exterior basis, so every basis tensor has charge
the sum of its polynomial and exterior weights. This proves
the actual algebraic character on all degrees, including
the simultaneous exterior charge contribution that cannot
be obtained by counting only polynomial monomials. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace AdS4CFT3.D4FluxActualNullFormBasisCharge
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P A Form actual cov zeroQ left_tmul right_tmul pP_apply xP_apply wA_apply cA)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualExteriorBasisCreation (basis_sorted)
open D4FluxActualNullCoframeTransform (plane positive weight evenAxis oddAxis realCov nullCov nullX nullify
  covTransform covTransform_basis nullCobasis nullCobasis_apply nullExbasis nullTensorBasis nullTensor_apply
  polynomialTransform poly_X)
open D4FluxActualFormHopfGenerator (firstAxis secondAxis generator charge charge_mem)
open D4FluxAmbientFormRotationCovariance (totalRot coordinateRot exteriorRot)
open D4FluxActualHopfNullFormCreation (nullOp null_apply polarity null_coordinate_charge null_covector_charge)
open MvPolynomial TensorProduct
open scoped TensorProduct

theorem axes_even (a:Fin 4):evenAxis a=firstAxis a:=rfl
theorem axes_odd (a:Fin 4):oddAxis a=secondAxis a:=rfl
theorem weight_polarity (i:Axis):weight i=polarity (positive i):=rfl
def covector (i:Axis):A:=CliffordAlgebra.ι zeroQ (nullCov i)

theorem null_covector_apply (i:Axis) (p:P) (a:A):
    nullOp actual.w (plane i) (positive i) (p⊗ₜ[ℂ]a)=p⊗ₜ[ℂ](covector i*a):=by
  rw [null_apply,←axes_even,←axes_odd,←weight_polarity]
  simp only [actual,right_tmul,wA_apply,←TensorProduct.tmul_smul,←TensorProduct.tmul_add]
  congr 1
  simp only [covector,nullCov,nullify,realCov,map_add,map_smul,cov,add_mul,smul_mul_assoc]
theorem null_coordinate_apply (i:Axis) (p:P) (a:A):
    nullOp actual.x (plane i) (positive i) (p⊗ₜ[ℂ]a)=(nullX i*p)⊗ₜ[ℂ]a:=by
  rw [null_apply,←axes_even,←axes_odd,←weight_polarity]
  simp only [actual,left_tmul,xP_apply,←TensorProduct.smul_tmul',←TensorProduct.add_tmul]
  congr 1
  rw [nullX,nullify,add_mul,smul_mul_assoc]
  rw [TensorProduct.add_tmul,TensorProduct.smul_tmul']

theorem vacuum_charge:((1:P)⊗ₜ[ℂ](1:A))∈charge 0:=by
  apply (charge_mem _ _).mpr
  simp only [Int.cast_zero,mul_zero,zero_smul,generator,LinearMap.sum_apply,totalRot,coordinateRot,exteriorRot,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,actual,left_tmul,right_tmul,pP_apply,
    cA,CliffordAlgebra.contractLeft_one,pderiv_one,TensorProduct.zero_tmul,TensorProduct.tmul_zero,
    map_zero,sub_zero,add_zero,Finset.sum_const_zero]

theorem null_exterior_word (s:S):nullExbasis s=((s.sort (·≤·)).map covector).prod:=by
  have H:nullExbasis s=ExteriorAlgebra.ιMulti_family ℂ s.card nullCobasis (Set.powersetCard.prodEquiv.symm s).2:=
    ExteriorAlgebra.basis_apply nullCobasis s
  rw [H]
  simp only [ExteriorAlgebra.ιMulti_family,ExteriorAlgebra.ιMulti_apply]
  let f:=Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm s).2
  have E:List.ofFn f=s.sort:=by
    rw [List.ofFn_eq_map]
    exact Finset.listMap_orderEmbOfFin_finRange _ _
  rw [←E,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  change ExteriorAlgebra.ι ℂ (nullCobasis (f i))=covector (f i)
  rw [nullCobasis_apply]
  rfl

def wordWeight (l:List Axis):ℤ:=(l.map weight).sum
def exteriorWeight (s:S):ℤ:=∑i∈s,weight i
def polynomialWeight (e:Axis→₀ℕ):ℤ:=∑i∈e.support,(e i:ℤ)*weight i
def tensorWeight (e:Axis→₀ℕ) (s:S):ℤ:=polynomialWeight e+exteriorWeight s
theorem word_charge (l:List Axis):((1:P)⊗ₜ[ℂ](l.map covector).prod)∈charge (wordWeight l):=by
  induction l with
  | nil=>exact vacuum_charge
  | cons i l IH=>
    have H:=null_covector_charge (plane i) (positive i) IH
    rw [null_covector_apply,←weight_polarity] at H
    simpa [wordWeight,add_comm] using H
theorem exterior_weight_word (s:S):wordWeight (s.sort (·≤·))=exteriorWeight s:=by
  induction s using Finset.induction_on_min with
  | empty=>simp [wordWeight,exteriorWeight]
  | insert i s h IH=>
    have H:i∉s:=fun hi=>lt_irrefl i (h _ hi)
    rw [wordWeight,Finset.sort_insert _ (fun j hj=>(h j hj).le) H,List.map_cons,List.sum_cons,
      exteriorWeight,Finset.sum_insert H]
    change weight i+wordWeight (s.sort (·≤·))=weight i+exteriorWeight s
    rw [IH]
theorem exterior_charge (s:S):((1:P)⊗ₜ[ℂ]nullExbasis s)∈charge (exteriorWeight s):=by
  rw [null_exterior_word,←exterior_weight_word]
  exact word_charge _
theorem one_coordinate_charge {q:ℤ} {p:P} {a:A} (h:(p⊗ₜ[ℂ]a)∈charge q) (i:Axis):
    ((nullX i*p)⊗ₜ[ℂ]a)∈charge (q+weight i):=by
  have H:=null_coordinate_charge (plane i) (positive i) h
  rwa [null_coordinate_apply,←weight_polarity] at H
theorem power_coordinate_charge {q:ℤ} {p:P} {a:A} (h:(p⊗ₜ[ℂ]a)∈charge q) (i:Axis) (n:ℕ):
    (((nullX i)^n*p)⊗ₜ[ℂ]a)∈charge (q+(n:ℤ)*weight i):=by
  induction n with
  | zero=>simpa using h
  | succ n IH=>
    have E:=one_coordinate_charge IH i
    rwa [←mul_assoc,←pow_succ',show q+(n:ℤ)*weight i+weight i=
      q+((n+1:ℕ):ℤ)*weight i by push_cast;ring] at E
theorem product_coordinate_charge {q:ℤ} {p:P} {a:A} (h:(p⊗ₜ[ℂ]a)∈charge q)
    (e:Axis→₀ℕ) (s:Finset Axis):
    (((∏i∈s,(nullX i)^(e i))*p)⊗ₜ[ℂ]a)∈charge (q+∑i∈s,(e i:ℤ)*weight i):=by
  induction s using Finset.induction_on with
  | empty=>simp;exact h
  | insert i s hi IH=>
    have E:=power_coordinate_charge IH i (e i)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,mul_assoc]
    convert E using 1 <;>abel
theorem null_basis_charge (e:Axis→₀ℕ) (s:S):
    nullTensorBasis (e,s)∈charge (tensorWeight e s):=by
  rw [nullTensor_apply,←prod_X_pow_eq_monomial,map_prod]
  simp only [map_pow,poly_X]
  have H:=product_coordinate_charge (exterior_charge s) e e.support
  simpa [tensorWeight,polynomialWeight,add_comm] using H
end D4FluxActualNullFormBasisCharge
#print axioms AdS4CFT3.D4FluxActualNullFormBasisCharge.null_basis_charge
