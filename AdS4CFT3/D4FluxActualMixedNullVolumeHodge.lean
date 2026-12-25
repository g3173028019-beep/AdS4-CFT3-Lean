import AdS4CFT3.D4FluxActualComplexVolumeHodge
import AdS4CFT3.D4FluxActualChargedHodgeShellTrace

/-! # Actual Hodge sign for every one-null-covector-per-plane four-form

The choices of null polarity may differ between the four complex
Cartesian planes. The same exact sixteen-term expansion in the
real orthonormal coframe now has a product of the four individual
roots. Complementing the real choices introduces the product of
the four inverse roots, which is precisely (-1)^number-of-minus
null covectors. Thus these true diagonal Hodge entries are
+1 at total exterior weights ±4 and 0, but −1 at total exterior
weights ±2. Paired occupancy sectors are treated separately by
the actual plane-number proof. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualMixedNullVolumeHodge
open D4FluxActualAmbientExteriorForms (A cov)
open D4FluxActualAmbientHodgeStar (exbasis hodgeA hodge_basis)
open D4FluxActualNullCoframeTransform (nullExbasis)
open D4FluxActualNullFormBasisCharge (null_exterior_word)
open D4FluxActualComplexVolumeHodge (Choices chosen chosen_word chosen_sorted chosen_sign chosen_complement
  flip flipEquiv count pick root null_covector_plane)
open D4FluxActualChargedHodgeShellTrace (exteriorDiagonal)

def coordCoeff (p c:Bool):ℂ:=if c then root p else 1
def coeff (b c:Choices):ℂ:=
  coordCoeff b.1 c.1*(coordCoeff b.2.1 c.2.1*(coordCoeff b.2.2.1 c.2.2.1*coordCoeff b.2.2.2 c.2.2.2))
def expand (b:Choices):A:=∑c:Choices,coeff b c • exbasis (chosen c)
theorem mixed_expansion (b:Choices):nullExbasis (chosen b)=expand b:=by
  rw [null_exterior_word,chosen_sorted]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,null_covector_plane]
  unfold expand
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,chosen_word,coeff,coordCoeff,pick,
    Bool.false_eq_true,if_false,if_true]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,one_mul,mul_one,one_smul]
  module
theorem coordCoeff_flip (p c:Bool):coordCoeff p c*(-1:ℂ)^c.toNat=
    (-root p)*coordCoeff p (!c):=by
  cases p <;>cases c <;>
    norm_num [coordCoeff,root,Bool.toNat_false,Bool.toNat_true,Complex.I_mul_I]
theorem product_roots (b:Choices):(-root b.1)*((-root b.2.1)*((-root b.2.2.1)*(-root b.2.2.2)))=
    (-1:ℂ)^count b:=by
  rcases b with ⟨a,b,c,d⟩
  cases a <;>cases b <;>cases c <;>cases d <;>
    norm_num [root,count,Bool.toNat_false,Bool.toNat_true,pow_succ,←mul_assoc,Complex.I_mul_I]
theorem mixed_flip_coefficient (b c:Choices):coeff b c*(-1:ℂ)^count c=(-1:ℂ)^count b*coeff b (flip c):=by
  unfold coeff count
  rw [pow_add,pow_add,pow_add]
  -- Multiplication is commutative, so group the four local factors.
  calc
    _=(coordCoeff b.1 c.1*(-1:ℂ)^c.1.toNat)*
      ((coordCoeff b.2.1 c.2.1*(-1:ℂ)^c.2.1.toNat)*
        ((coordCoeff b.2.2.1 c.2.2.1*(-1:ℂ)^c.2.2.1.toNat)*
          (coordCoeff b.2.2.2 c.2.2.2*(-1:ℂ)^c.2.2.2.toNat))):=by ring
    _=((-root b.1)*((-root b.2.1)*((-root b.2.2.1)*(-root b.2.2.2))))*
      (coordCoeff b.1 (!c.1)*(coordCoeff b.2.1 (!c.2.1)*
        (coordCoeff b.2.2.1 (!c.2.2.1)*coordCoeff b.2.2.2 (!c.2.2.2)))):=by
      simp only [coordCoeff_flip]
      ring
    _=_:=by rw [product_roots];rfl
theorem mixed_volume_hodge (b:Choices):
    hodgeA (nullExbasis (chosen b))=(-1:ℂ)^count b • nullExbasis (chosen b):=by
  rw [mixed_expansion,expand,map_sum,Finset.smul_sum]
  calc
    _=∑c:Choices,(-1:ℂ)^count b • (coeff b (flip c) • exbasis (chosen (flip c))):=by
      apply Finset.sum_congr rfl
      intro c _
      rw [map_smul,hodge_basis,chosen_complement,chosen_sign,smul_smul,mixed_flip_coefficient,smul_smul]
    _=_:=Fintype.sum_equiv flipEquiv _ _ (fun _=>rfl)
theorem chosen_diagonal (b:Choices):exteriorDiagonal (chosen b)=(-1:ℂ)^count b:=by
  rw [exteriorDiagonal,mixed_volume_hodge,map_smul,Finsupp.smul_apply,smul_eq_mul,Module.Basis.repr_self_apply,if_pos rfl,mul_one]
end D4FluxActualMixedNullVolumeHodge
#print axioms AdS4CFT3.D4FluxActualMixedNullVolumeHodge.mixed_volume_hodge
#print axioms AdS4CFT3.D4FluxActualMixedNullVolumeHodge.chosen_diagonal
