import AdS4CFT3.D4FluxActualFormCartanNullCreation
import AdS4CFT3.D4FluxActualSpinPlanePolynomialCharge

/-! # The actual null polynomial-exterior basis diagonalizes all Cartan planes

Construct each genuine basis tensor from the true vacuum
using actual ordered exterior creation and ordinary
polynomial coordinate multiplication. Their individual
weight steps give the literal four-vector of eigenvalues
for every basis tensor, including actual exterior index
contributions. Thus the joint Cartan eigenspaces of the
original form differential operators have a real basis
description in the already verified null coframe.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanBasis
open D4FluxActualFormCartanGenerator (planeGenerator planeCharge plane_charge_mem formCartan formCartan_mem)
open D4FluxActualFormCartanNullCreation (coordinate_plane_charge exterior_plane_charge)
open D4FluxActualNullFormBasisCharge (covector null_covector_apply null_coordinate_apply null_exterior_word)
open D4FluxActualNullCoframeTransform (plane positive nullExbasis nullTensorBasis nullTensor_apply polynomialTransform poly_X nullX)
open D4FluxActualHopfNullFormCreation (nullOp)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxActualAmbientExteriorForms (P A Form actual left_tmul right_tmul pP_apply cA)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxAmbientFormOscillator (Axis)
open D4FluxAmbientFormRotationCovariance (totalRot coordinateRot exteriorRot)
open MvPolynomial TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def exteriorPlaneWeight (a:Fin 4) (s:S):ℤ:=∑i∈s,slotPlaneWeight a i

def formPlaneWeight (a:Fin 4) (e:Axis→₀ℕ) (s:S):ℤ:=planeMonWeight a e+exteriorPlaneWeight a s

def formWeightVector (e:Axis→₀ℕ) (s:S):Fin 4→ℤ:=fun a=>formPlaneWeight a e s

theorem plane_vacuum (a:Fin 4):((1:P)⊗ₜ[ℂ](1:A))∈planeCharge a 0:=by
  apply (plane_charge_mem _ _ _).mpr
  simp only [Int.cast_zero,mul_zero,zero_smul,planeGenerator,totalRot,coordinateRot,exteriorRot,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,actual,left_tmul,right_tmul,pP_apply,
    cA,CliffordAlgebra.contractLeft_one,pderiv_one,TensorProduct.zero_tmul,TensorProduct.tmul_zero,
    map_zero,sub_zero,add_zero]

def planeWordWeight (a:Fin 4) (l:List Axis):ℤ:=(l.map (slotPlaneWeight a)).sum

theorem word_plane_charge (a:Fin 4) (l:List Axis):
    ((1:P)⊗ₜ[ℂ](l.map covector).prod)∈planeCharge a (planeWordWeight a l):=by
  induction l with
  | nil=>exact plane_vacuum a
  | cons i l IH=>
    have W:=exterior_plane_charge a i IH
    rw [null_covector_apply] at W
    simpa [planeWordWeight,add_comm] using W

theorem sorted_plane_word (a:Fin 4) (s:S):planeWordWeight a (s.sort (·≤·))=exteriorPlaneWeight a s:=by
  induction s using Finset.induction_on_min with
  | empty=>simp [planeWordWeight,exteriorPlaneWeight]
  | insert i s h IH=>
    have H:i∉s:=fun hi=>lt_irrefl i (h _ hi)
    rw [planeWordWeight,Finset.sort_insert _ (fun j hj=>(h j hj).le) H,List.map_cons,List.sum_cons,
      exteriorPlaneWeight,Finset.sum_insert H]
    change slotPlaneWeight a i+planeWordWeight a (s.sort (·≤·))=slotPlaneWeight a i+_
    rw [IH]

theorem exterior_basis_plane (a:Fin 4) (s:S):((1:P)⊗ₜ[ℂ]nullExbasis s)∈planeCharge a (exteriorPlaneWeight a s):=by
  rw [null_exterior_word,←sorted_plane_word]
  exact word_plane_charge a _

theorem one_coordinate_plane (a:Fin 4) {q:ℤ} {p:P} {s:A} (H:(p⊗ₜ[ℂ]s)∈planeCharge a q) (i:Axis):
    ((nullX i*p)⊗ₜ[ℂ]s)∈planeCharge a (q+slotPlaneWeight a i):=by
  have E:=coordinate_plane_charge a i H
  rwa [null_coordinate_apply] at E

theorem power_coordinate_plane (a:Fin 4) {q:ℤ} {p:P} {s:A} (H:(p⊗ₜ[ℂ]s)∈planeCharge a q) (i:Axis) (n:ℕ):
    (((nullX i)^n*p)⊗ₜ[ℂ]s)∈planeCharge a (q+(n:ℤ)*slotPlaneWeight a i):=by
  induction n with
  | zero=>simpa using H
  | succ n IH=>
    have E:=one_coordinate_plane a IH i
    rwa [←mul_assoc,←pow_succ',show q+(n:ℤ)*slotPlaneWeight a i+slotPlaneWeight a i=
      q+((n+1:ℕ):ℤ)*slotPlaneWeight a i by push_cast;ring] at E

theorem product_coordinate_plane (a:Fin 4) {q:ℤ} {p:P} {s:A} (H:(p⊗ₜ[ℂ]s)∈planeCharge a q)
    (e:Axis→₀ℕ) (M:Finset Axis):
    (((∏i∈M,(nullX i)^(e i))*p)⊗ₜ[ℂ]s)∈planeCharge a (q+∑i∈M,(e i:ℤ)*slotPlaneWeight a i):=by
  induction M using Finset.induction_on with
  | empty=>simp;exact H
  | insert i M hi IH=>
    have E:=power_coordinate_plane a IH i (e i)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,mul_assoc]
    convert E using 1 <;>abel

theorem planeMon_support (a:Fin 4) (e:Axis→₀ℕ):
    planeMonWeight a e=∑i∈e.support,(e i:ℤ)*slotPlaneWeight a i:=by
  unfold planeMonWeight
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ H
  simp [Finsupp.notMem_support_iff.mp H]

theorem true_form_basis_plane (a:Fin 4) (e:Axis→₀ℕ) (s:S):
    nullTensorBasis (e,s)∈planeCharge a (formPlaneWeight a e s):=by
  rw [nullTensor_apply,←prod_X_pow_eq_monomial,map_prod]
  simp only [map_pow,poly_X]
  have H:=product_coordinate_plane a (exterior_basis_plane a s) e e.support
  simpa [formPlaneWeight,planeMon_support,add_comm] using H

theorem true_form_basis_Cartan (e:Axis→₀ℕ) (s:S):nullTensorBasis (e,s)∈formCartan (formWeightVector e s):=by
  apply (formCartan_mem _ _).mpr
  intro a
  exact (plane_charge_mem _ _ _).mp (true_form_basis_plane a e s)

end D4FluxActualFormCartanBasis
#print axioms AdS4CFT3.D4FluxActualFormCartanBasis.true_form_basis_Cartan
