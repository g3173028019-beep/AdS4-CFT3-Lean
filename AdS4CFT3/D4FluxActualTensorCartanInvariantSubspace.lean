import AdS4CFT3.D4FluxActualTensorCartanJointRank

/-! # Literal restriction of four-circle actions to invariant submodules

Every genuine preserved subspace inherits precisely the
original linear plane action on its underlying vectors.
The ordinary fixed-subspace and joint-character conditions
therefore agree with the original ambient geometry, not
with an abstract representation chosen afterward.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanInvariantSubspace
open D4FluxActualTensorCartanReynolds (FourCircle jointFixed joint_mem)
open D4FluxActualTensorExactReynolds (fixed_character)
open D4FluxActualFormCircleCharacter (angle)
variable {E:Type*} [AddCommGroup E] [Module ℂ E]

def subFour (A:FourCircle E) (V:Submodule ℂ E)
    (P:∀a:Fin 4,∀t:ℝ,∀v:E,v∈V→(A.plane a).turn t v∈V):FourCircle V where
  plane a:=
    { turn:=fun t=>
        { toFun:=fun v=>⟨(A.plane a).turn t v.val,P a t v.val v.2⟩
          map_add':=fun u v=>Subtype.ext (map_add _ u.val v.val)
          map_smul':=fun r v=>Subtype.ext (map_smul _ r v.val) }
      zero:=fun v=>Subtype.ext ((A.plane a).zero v.val)
      add:=fun t s v=>Subtype.ext ((A.plane a).add t s v.val)
      period:=fun t v=>Subtype.ext ((A.plane a).period t v.val) }
  commute a b t s v:=Subtype.ext (A.commute a b t s v.val)

theorem subFour_val (A:FourCircle E) (V:Submodule ℂ E)
    (P:∀a:Fin 4,∀t:ℝ,∀v:E,v∈V→(A.plane a).turn t v∈V)
    (a:Fin 4) (t:ℝ) (v:V):
    (((subFour A V P).plane a).turn t v).val=(A.plane a).turn t v.val:=rfl

theorem joint_subFour_mem (A:FourCircle E) (V:Submodule ℂ E)
    (P:∀a:Fin 4,∀t:ℝ,∀v:E,v∈V→(A.plane a).turn t v∈V)
    (k:ℕ) (q:Fin 4→ℤ) (v:V):
    v∈jointFixed (subFour A V P) k q↔v.val∈jointFixed A k q:=by
  rw [joint_mem,joint_mem]
  apply forall_congr'
  intro a
  rw [fixed_character,fixed_character]
  constructor
  · exact congrArg Subtype.val
  · intro E
    exact Subtype.ext E

end D4FluxActualTensorCartanInvariantSubspace
#print axioms AdS4CFT3.D4FluxActualTensorCartanInvariantSubspace.joint_subFour_mem
