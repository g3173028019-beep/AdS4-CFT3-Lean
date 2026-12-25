import AdS4CFT3.D4FluxAmbientHodgeBasisSigns

/-! # Actual exterior degree, parity and complementary grade

The exterior number operator is the sum of creation-contraction
products. On each true ordered basis wedge it is its cardinality;
the genuine parity map and degree projectors therefore commute
with this operator. The Hodge star changes degree p to 8−p.
The tensor-valued ambient de Rham calculus will use these exact
identities, rather than assign a degree tag to a wave. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualExteriorGradeParity
open D4FluxAmbientFormOscillator (Axis End compose_apply)
open D4FluxActualAmbientExteriorForms (A wA cA)
open D4FluxActualAmbientHodgeStar (S exbasis hodgeA complement comp_card hodge_basis
  hodge_square_basis)
open D4FluxActualExteriorBasisCreation (lower creation_out contraction_absent contraction_present)
open D4FluxAmbientHodgeBasisSigns (lower_insert_same hodge_wedge_basis hodge_contract_basis)

def numberA:End A:=∑i:Axis,(wA i).comp (cA i)
def parityA:End A:=exbasis.constr ℂ fun s=>((-1:ℂ)^s.card) • exbasis s
def partA (s:S):End A where
  toFun a:=exbasis.repr a s • exbasis s
  map_add' a b:=by simp [map_add,add_smul]
  map_smul' r a:=by simp [map_smul,smul_smul]
theorem part_apply (s:S) (a:A):partA s a=exbasis.repr a s • exbasis s:=rfl
theorem part_basis (s t:S):partA s (exbasis t)=if t=s then exbasis s else 0:=by
  simp [partA,Module.Basis.repr_self,Finsupp.single_apply,eq_comm]
theorem part_sum (a:A):(∑s:S,partA s a)=a:=exbasis.sum_repr a
theorem parity_basis (s:S):parityA (exbasis s)=(-1:ℂ)^s.card • exbasis s:=
  Module.Basis.constr_basis _ _ _ _

theorem lower_erase_same (i:Axis) (s:S) (hi:i∈s):lower i (s.erase i)=lower i s:=by
  rw [←lower_insert_same i (s.erase i),Finset.insert_erase hi]
theorem occupancy (i:Axis) (s:S):wA i (cA i (exbasis s))=if i∈s then exbasis s else 0:=by
  by_cases H:i∈s
  · rw [contraction_present i s H,map_smul,creation_out i (s.erase i) (Finset.notMem_erase _ _),
      Finset.insert_erase H,lower_erase_same i s H,smul_smul,←pow_add,←two_mul,pow_mul]
    norm_num [H]
  · rw [contraction_absent i s H,map_zero,if_neg H]
theorem number_basis (s:S):numberA (exbasis s)=(s.card:ℂ) • exbasis s:=by
  simp only [numberA,LinearMap.sum_apply,LinearMap.comp_apply,occupancy]
  rw [←Finset.sum_filter]
  simp
  rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
theorem number_part (s:S) (a:A):numberA (partA s a)=(s.card:ℂ) • partA s a:=by
  rw [part_apply,map_smul,number_basis,smul_comm]
theorem part_number (s:S) (a:A):partA s (numberA a)=numberA (partA s a):=by
  have H:(partA s).comp numberA=numberA.comp (partA s):=by
    apply exbasis.ext
    intro t
    simp only [LinearMap.comp_apply,number_basis,map_smul,part_basis]
    split_ifs with h
    · subst t;rw [number_basis]
    · simp
  exact DFunLike.congr_fun H a
theorem parity_part (s:S) (a:A):parityA (partA s a)=(-1:ℂ)^s.card • partA s a:=by
  rw [part_apply,map_smul,parity_basis,smul_comm]
theorem hodge_number (a:A):numberA (hodgeA a)=(8:ℂ) • hodgeA a-hodgeA (numberA a):=by
  have H:numberA.comp hodgeA=(8:ℂ) • hodgeA-hodgeA.comp numberA:=by
    apply exbasis.ext
    intro s
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,number_basis,map_smul,hodge_basis,smul_smul]
    have E:((complement s).card:ℂ)=8-(s.card:ℂ):=by
      have N:=comp_card s
      have C:(s.card:ℂ)+((complement s).card:ℂ)=8:=by exact_mod_cast N
      linear_combination C
    rw [E,←sub_smul]
    congr 1
    ring
  exact DFunLike.congr_fun H a
theorem hodge_part_square (s:S) (a:A):
    hodgeA (hodgeA (partA s a))=(-1:ℂ)^(s.card*(complement s).card) • partA s a:=by
  rw [part_apply,map_smul,map_smul,hodge_square_basis,smul_comm]
theorem hodge_wedge (i:Axis) (a:A):hodgeA (wA i a)=cA i (hodgeA (parityA a)):=by
  have H:hodgeA.comp (wA i)=(cA i).comp (hodgeA.comp parityA):=by
    apply exbasis.ext
    intro s
    simp only [LinearMap.comp_apply,hodge_wedge_basis,parity_basis,map_smul]
  exact DFunLike.congr_fun H a
theorem hodge_contract (i:Axis) (a:A):hodgeA (cA i a)= -wA i (hodgeA (parityA a)):=by
  have H:hodgeA.comp (cA i)=-((wA i).comp (hodgeA.comp parityA)):=by
    apply exbasis.ext
    intro s
    simp only [LinearMap.comp_apply,LinearMap.neg_apply,hodge_contract_basis,parity_basis,map_smul,
      pow_succ,mul_smul,neg_one_smul,smul_neg]
  exact DFunLike.congr_fun H a
end AdS4CFT3.D4FluxActualExteriorGradeParity
#print axioms AdS4CFT3.D4FluxActualExteriorGradeParity.number_basis
#print axioms AdS4CFT3.D4FluxActualExteriorGradeParity.hodge_wedge
#print axioms AdS4CFT3.D4FluxActualExteriorGradeParity.hodge_contract
