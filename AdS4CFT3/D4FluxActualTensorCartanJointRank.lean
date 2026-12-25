import AdS4CFT3.D4FluxActualTensorCartanReynolds

/-! # Genuine joint-character exact kernel rank

The true kernel of the above restricted rank map is linearly
equivalent to the joint four-character subspace of its
original kernel. No rank dimension is assumed; equivariance
and the already checked Reynolds preimage give the exact
rank-nullity equality.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanJointRank
open D4FluxActualTensorCartanReynolds
open D4FluxActualTensorExactReynolds
open D4FluxActualTensorReynoldsRank (kerCircle)
open D4FluxActualFormCircleCharacter (angle)
variable {E F:Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

def kerFour (A:FourCircle E) (B:FourCircle F) (L:E→ₗ[ℂ]F) (H:Equivariant A B L):
    FourCircle (LinearMap.ker L) where
  plane a:=kerCircle (A.plane a) (B.plane a) L (H a)
  commute a b t s v:=Subtype.ext (A.commute a b t s v.val)

theorem joint_kernel_val (A:FourCircle E) (B:FourCircle F) (L:E→ₗ[ℂ]F)
    (H:Equivariant A B L) (k:ℕ) (q:Fin 4→ℤ) (v:LinearMap.ker L):
    v∈jointFixed (kerFour A B L H) k q↔v.val∈jointFixed A k q:=by
  rw [joint_mem,joint_mem]
  apply forall_congr'
  intro a
  rw [fixed_character,fixed_character]
  constructor
  · exact congrArg Subtype.val
  · intro e
    exact Subtype.ext e

def kernelJointEquiv (A:FourCircle E) (B:FourCircle F) (L:E→ₗ[ℂ]F)
    (H:Equivariant A B L) (k:ℕ) (q:Fin 4→ℤ):
    LinearMap.ker (restrictJoint A B L H k q)≃ₗ[ℂ]jointFixed (kerFour A B L H) k q where
  toFun v:=⟨⟨v.val.val,LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp v.2))⟩,
    (joint_kernel_val _ _ _ _ _ _ _).mpr v.val.2⟩
  invFun v:=⟨⟨v.val.val,(joint_kernel_val _ _ _ _ _ _ _).mp v.2⟩,
    LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp v.val.2))⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem joint_rank_add [Module.Finite ℂ E]
    (A:FourCircle E) (B:FourCircle F) (L:E→ₗ[ℂ]F) (H:Equivariant A B L)
    (S:Function.Surjective L) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    Module.finrank ℂ (jointFixed B k q)+Module.finrank ℂ (jointFixed (kerFour A B L H) k q)=
      Module.finrank ℂ (jointFixed A k q):=by
  have E:=LinearMap.finrank_range_add_finrank_ker (restrictJoint A B L H k q)
  rw [LinearMap.range_eq_top.mpr (joint_surjective A B L H S hk q),finrank_top,
    (kernelJointEquiv A B L H k q).finrank_eq] at E
  exact E

end D4FluxActualTensorCartanJointRank
#print axioms AdS4CFT3.D4FluxActualTensorCartanJointRank.joint_rank_add
