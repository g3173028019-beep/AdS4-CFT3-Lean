import AdS4CFT3.D4FluxActualFormCartanHodgeTrace
import AdS4CFT3.D4FluxActualFormCartanHarmonicRank
import AdS4CFT3.D4FluxActualSignedChargedDoubleFischer

/-! # Exact signed rank of true four-Cartan middle-form homogeneous shells

On the real invariant middle shell the actual star squares
to one, so half(1±star) is the genuine projection onto
the corresponding sign. Its rank equals its actual
trace, retaining the nontrivial exterior diagonal at
the specified four Cartan weights. This computes the
signed homogeneous multiplicities without assuming
the two true helicities have equal rank.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanSignedShellRank
open D4FluxActualFormCartanHodgeTrace (cartanShellStar cartanShellStar_involution actual_cartan_shell_trace)
open D4FluxActualFormCartanShellRank (CartanFormLabel formCartanShell true_form_shell_rank_card)
open D4FluxActualChargedHodgeShellTrace (exteriorDiagonal)
open D4FluxActualClosedMiddleFormSplit (eps eps_square)
open D4FluxActualSignedChargedFischer (eigen eigen_mem)
open D4FluxActualAmbientHodgeStar (hodge)
open D4FluxActualAmbientExteriorForms (Form)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

abbrev SignedCartanShell (n:ℕ) (h:Bool) (q:Fin 4→ℤ):=
  eigen (formCartanShell n 4 q) h

def signedCartanSub (n:ℕ) (h:Bool) (q:Fin 4→ℤ):Submodule ℂ (formCartanShell n 4 q) where
  carrier:={f|cartanShellStar n q f=eps h • f}
  zero_mem':=by simp
  add_mem':=by
    intro f g F G
    change cartanShellStar n q (f+g)=eps h • (f+g)
    rw [map_add,F,G,smul_add]
  smul_mem':=by
    intro a f F
    change cartanShellStar n q (a • f)=eps h • (a • f)
    rw [map_smul,F,smul_comm]

def signCartanEquiv (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    signedCartanSub n h q≃ₗ[ℂ]SignedCartanShell n h q where
  toFun T:=⟨T.val.val,(eigen_mem _ _ _).mpr ⟨T.val.2,congrArg Subtype.val T.2⟩⟩
  invFun T:=⟨⟨T.val,T.2.1⟩,Subtype.ext ((eigen_mem _ _ _).mp T.2).2⟩
  left_inv T:=Subtype.ext (Subtype.ext rfl)
  right_inv T:=Subtype.ext rfl
  map_add' T U:=Subtype.ext rfl
  map_smul' a T:=Subtype.ext rfl

def signedCartanHalf (n:ℕ) (h:Bool) (q:Fin 4→ℤ):formCartanShell n 4 q→ₗ[ℂ]formCartanShell n 4 q:=
  (1/2:ℂ) • (LinearMap.id+eps h • cartanShellStar n q)

theorem signedCartanHalf_apply (n:ℕ) (h:Bool) (q:Fin 4→ℤ) (T:formCartanShell n 4 q):
    signedCartanHalf n h q T=(1/2:ℂ) • (T+eps h • cartanShellStar n q T):=rfl

theorem signedCartanHalf_mem (n:ℕ) (h:Bool) (q:Fin 4→ℤ) (T:formCartanShell n 4 q):
    signedCartanHalf n h q T∈signedCartanSub n h q:=by
  change cartanShellStar n q (signedCartanHalf n h q T)=eps h • signedCartanHalf n h q T
  rw [signedCartanHalf_apply,map_smul,map_add,map_smul,cartanShellStar_involution]
  simp only [smul_add,smul_smul]
  rw [show eps h*((1/2:ℂ)*eps h)=(1/2:ℂ) by
    rw [←mul_assoc,mul_comm (eps h) (1/2),mul_assoc,eps_square,mul_one]]
  rw [mul_comm (eps h) (1/2),add_comm]

theorem signedCartanHalf_fixed (n:ℕ) (h:Bool) (q:Fin 4→ℤ) {T:formCartanShell n 4 q}
    (H:T∈signedCartanSub n h q):signedCartanHalf n h q T=T:=by
  change cartanShellStar n q T=eps h • T at H
  rw [signedCartanHalf_apply,H,smul_smul,eps_square,one_smul]
  module

theorem signedCartanHalf_isProj (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    LinearMap.IsProj (signedCartanSub n h q) (signedCartanHalf n h q):=
  ⟨signedCartanHalf_mem n h q,fun _=>signedCartanHalf_fixed n h q⟩

theorem true_signed_cartan_shell_trace (n:ℕ) (h:Bool) (q:Fin 4→ℤ):
    (Module.finrank ℂ (SignedCartanShell n h q):ℂ)=
      (1/2:ℂ)*((Fintype.card (CartanFormLabel n 4 q):ℂ)+
        eps h*∑i:CartanFormLabel n 4 q,exteriorDiagonal i.val.2.val):=by
  letI:Module.Free ℂ (↥(formCartanShell n 4 q)):=Module.Free.of_divisionRing ℂ (↥(formCartanShell n 4 q))
  have E:=(signedCartanHalf_isProj n h q).trace
  rw [(signCartanEquiv n h q).finrank_eq] at E
  rw [←E,signedCartanHalf,map_smul,map_add,map_smul,
    LinearMap.trace_id ℂ (M:=↥(formCartanShell n 4 q)),
    true_form_shell_rank_card,actual_cartan_shell_trace]
  simp only [smul_eq_mul]

end D4FluxActualFormCartanSignedShellRank
#print axioms AdS4CFT3.D4FluxActualFormCartanSignedShellRank.true_signed_cartan_shell_trace
