import AdS4CFT3.D4FluxActualNullFormBasisCharge

/-! # Actual complex volume forms and their outward round Hodge sign

The extremal Hopf charge ±4 exterior basis vector is the
holomorphic or antiholomorphic complex volume. Expand the
four genuine null covectors in their sixteen actual Cartesian
basis wedges, one choice in each complex plane. The real
Hodge complement flips all four choices; its sign is exactly
(-1)^number-of-odd-axes. The actual holomorphic and
antiholomorphic volume forms are both self-dual in the
outward complex orientation of ℝ⁸, as needed for the
first charged curl quotient regression. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualComplexVolumeHodge
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (A Cov cov zeroQ basis)
open D4FluxActualAmbientHodgeStar (S exbasis hodgeA hodge_basis complement crossing sign)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis nullCov nullify null_even null_odd realCov nullExbasis)
open D4FluxActualNullFormBasisCharge (covector null_exterior_word)
open D4FluxActualExteriorBasisCreation (basis_sorted)
abbrev Choices:=Bool×Bool×Bool×Bool
def pick (b:Bool) (a:Fin 4):Axis:=if b then oddAxis a else evenAxis a
def chosen (b:Choices):S:={pick b.1 0,pick b.2.1 1,pick b.2.2.1 2,pick b.2.2.2 3}
def count (b:Choices):ℕ:=b.1.toNat+b.2.1.toNat+b.2.2.1.toNat+b.2.2.2.toNat
def flip (b:Choices):Choices:=(!b.1,!b.2.1,!b.2.2.1,!b.2.2.2)
def flipEquiv:Choices≃Choices where
  toFun:=flip
  invFun:=flip
  left_inv b:=by rcases b with ⟨a,b,c,d⟩;simp [flip]
  right_inv b:=by rcases b with ⟨a,b,c,d⟩;simp [flip]
theorem chosen_sorted (b:Choices):
    (chosen b).sort=[pick b.1 0,pick b.2.1 1,pick b.2.2.1 2,pick b.2.2.2 3]:=by
  rcases b with ⟨a,b,c,d⟩
  cases a <;>cases b <;>cases c <;>cases d <;>unfold chosen <;>
    rw [Finset.sort_insert _ (by decide) (by decide),Finset.sort_insert _ (by decide) (by decide),
      Finset.sort_insert _ (by decide) (by decide)] <;>simp
theorem chosen_complement (b:Choices):complement (chosen b)=chosen (flip b):=by
  rcases b with ⟨a,b,c,d⟩
  cases a <;>cases b <;>cases c <;>cases d <;>decide
theorem chosen_crossing (b:Choices):crossing (chosen b)=6+count b:=by
  rcases b with ⟨a,b,c,d⟩
  cases a <;>cases b <;>cases c <;>cases d <;>decide
theorem chosen_sign (b:Choices):sign (chosen b)=(-1:ℂ)^count b:=by
  rw [sign,chosen_crossing,pow_add]
  norm_num
theorem chosen_word (b:Choices):exbasis (chosen b)=
    cov (pick b.1 0)*(cov (pick b.2.1 1)*(cov (pick b.2.2.1 2)*cov (pick b.2.2.2 3))):=by
  rw [basis_sorted,chosen_sorted]
  simp
def volumeSubset (h:Bool):S:=chosen (h,h,h,h)
def root (h:Bool):ℂ:=if h then -Complex.I else Complex.I
theorem null_covector_plane (h:Bool) (a:Fin 4):
    covector (pick h a)=cov (evenAxis a)+root h • cov (oddAxis a):=by
  cases h
  · rw [pick,if_neg (by decide),root,if_neg (by decide)]
    simp [covector,nullCov,null_even,realCov,cov,map_add,map_smul]
  · rw [pick,if_pos (by decide),root,if_pos (by decide)]
    simp [covector,nullCov,null_odd,realCov,cov,map_sub,map_smul,sub_eq_add_neg,neg_smul]
def volumeExpansion (h:Bool):A:=∑b:Choices,(root h)^count b • exbasis (chosen b)
theorem volume_expands (h:Bool):nullExbasis (volumeSubset h)=volumeExpansion h:=by
  rw [null_exterior_word,volumeSubset,chosen_sorted]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,null_covector_plane]
  unfold volumeExpansion
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,chosen_word,count,Bool.toNat_false,Bool.toNat_true,pick,
    Bool.false_eq_true,if_false,if_true]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul]
  -- Expand all sixteen terms in the ordered four-plane product;
  -- the coefficients differ only by the power of the common root.
  simp only [pow_zero,pow_one,one_smul,zero_add,add_zero]
  module
  all_goals ring
theorem flip_coefficient (h:Bool) (b:Choices):
    (root h)^count b * (-1:ℂ)^count b=(root h)^count (flip b):=by
  rcases b with ⟨a,b,c,d⟩
  cases h <;>cases a <;>cases b <;>cases c <;>cases d <;>
    norm_num [root,count,flip,Bool.toNat_false,Bool.toNat_true,pow_succ,←mul_assoc,Complex.I_mul_I]
theorem actual_volume_selfdual (h:Bool):hodgeA (nullExbasis (volumeSubset h))=nullExbasis (volumeSubset h):=by
  rw [volume_expands,volumeExpansion,map_sum]
  calc
    _=∑b:Choices,(root h)^count (flip b) • exbasis (chosen (flip b)):=by
      apply Finset.sum_congr rfl
      intro b _
      rw [map_smul,hodge_basis,chosen_complement,chosen_sign,smul_smul,flip_coefficient]
    _=_:=Fintype.sum_equiv flipEquiv _ _ (fun _=>rfl)
end D4FluxActualComplexVolumeHodge
#print axioms AdS4CFT3.D4FluxActualComplexVolumeHodge.actual_volume_selfdual
