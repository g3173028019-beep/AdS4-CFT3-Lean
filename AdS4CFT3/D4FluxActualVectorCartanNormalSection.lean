import AdS4CFT3.D4FluxActualTensorCartanPhysicalActions

/-! # True divergence-free harmonic-vector normal surjection

The genuine scalar normal contraction on the original
harmonic vector divergence kernel is harmonic one degree
higher. The literal normalized derivative of that actual
scalar harmonic gives a surjective section. The original
real single-plane polynomial contraction intertwines this
true map, hence its kernel carries the actual four-circle
action. This is separated from the finite scalar rank
sequence and its residue summation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualVectorCartanNormalSection
open D4FluxActualTensorCartanPhysicalActions
open D4FluxActualTensorCartanReynolds (FourCircle Equivariant)
open D4FluxActualTensorCartanJointRank (kerFour)
open D4FluxActualTensorCartanContractions (actual_plane_vector_normal)
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorRankMaps
open D4FluxActualTensorPolynomialTT
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

theorem VD_div_zero (n:ℕ) (v:VD n):vD v.val.val=0:=
  congrArg Subtype.val (LinearMap.mem_ker.mp v.2)

def vectorNormalMap (n:ℕ):VD n→ₗ[ℂ]H (n+2) where
  toFun v:=⟨vN v.val.val,(H_mem _ _).mpr (normal_h ((V_mem _ _).mp v.val.2) (VD_div_zero n v))⟩
  map_add' u v:=Subtype.ext (vN_add u.val.val v.val.val)
  map_smul' r v:=Subtype.ext (vN_smul r v.val.val)

theorem actual_vector_normal_surj (n:ℕ):Function.Surjective (vectorNormalMap n):=by
  intro f
  let v:VecField:=((n+2:ℕ):ℂ)⁻¹ • grad f.val
  have H:scalarHarmonic (n+2) f.val:=(H_mem _ _).mp f.2
  have V0:vH (n+1) (grad f.val):=by simpa using grad_h H
  have V:vH (n+1) v:=fun i=>h_smul _ (V0 i)
  have D:vD v=0:=by
    rw [show v=((n+2:ℕ):ℂ)⁻¹ • grad f.val from rfl,vD_smul,div_grad,H.2,smul_zero]
  have F:((n+2:ℕ):ℂ)≠0:=by exact_mod_cast (show n+2≠0 by omega)
  refine ⟨⟨⟨v,(V_mem _ _).mpr V⟩,LinearMap.mem_ker.mpr (Subtype.ext D)⟩,Subtype.ext ?_⟩
  change vN v=f.val
  rw [show v=((n+2:ℕ):ℂ)⁻¹ • grad f.val from rfl,vN_smul,normal_grad,H.1,smul_smul,inv_mul_cancel₀ F,one_smul]

theorem actual_vector_normal_equivariant (n:ℕ):
    Equivariant (vdFour n) (scalarHarmFour (n+2)) (vectorNormalMap n):=by
  intro a t v
  exact Subtype.ext (actual_plane_vector_normal a t v.val.val)

abbrev Transverse (n:ℕ):=LinearMap.ker (vectorNormalMap n)

def transverseFour (n:ℕ):FourCircle (Transverse n):=
  kerFour (vdFour n) (scalarHarmFour (n+2)) (vectorNormalMap n) (actual_vector_normal_equivariant n)

theorem actual_transverse_constraints (n:ℕ) (v:Transverse n):
    vH (n+1) v.val.val.val∧vD v.val.val.val=0∧vN v.val.val.val=0:=by
  refine ⟨(V_mem _ _).mp v.val.val.2,VD_div_zero n v.val,?_⟩
  exact congrArg Subtype.val (LinearMap.mem_ker.mp v.2)


end D4FluxActualVectorCartanNormalSection
#print axioms AdS4CFT3.D4FluxActualVectorCartanNormalSection.actual_vector_normal_surj
#print axioms AdS4CFT3.D4FluxActualVectorCartanNormalSection.actual_vector_normal_equivariant
