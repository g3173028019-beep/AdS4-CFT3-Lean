import AdS4CFT3.D4FluxActualMultiflavorResidualRing

/-! # Exact center-of-mass and relative four-flavor Cartesian coordinates

For a nonempty rank N+1 Cartan configuration split each flavor
into the actual arithmetic mean and N independent sum-zero
relative coordinates. The omitted relative row is fixed by
minus the sum of the remaining rows. These formulas define
mutually inverse polynomial algebra substitutions. The genuine
Weyl group fixes the mean and acts only on the relative
coordinates. This is the precise classical center-of-mass
separation underlying the level-one free singleton factor.
For k>1 independent residual phase actions do not in general
preserve this separation; no such claim is made. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCenterRelativeCoordinates
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorPhysicalSelection (Slot)
open D4FluxActualSingleFlavorDressingImage (permuteSlots)
set_option backward.isDefEq.respectTransparency false
variable (N:ℕ)
abbrev FrameVars:=Sum (Fin 4) (Fin N×Fin 4)
abbrev Frame:=MvPolynomial (FrameVars N) ℂ
abbrev Rel:=MvPolynomial (Fin N×Fin 4) ℂ
def center (a:Fin 4):Polys (N+1):=
  C ((N+1:ℂ)⁻¹)*∑i:Fin (N+1),X (i,a)
def relative (j:Fin N) (a:Fin 4):Polys (N+1):=X (j.succ,a)-center N a
def cX (a:Fin 4):Frame N:=X (Sum.inl a)
def rX (j:Fin N) (a:Fin 4):Frame N:=X (Sum.inr (j,a))
def relValue (i:Fin (N+1)) (a:Fin 4):Frame N:=
  Fin.cases (-(∑j:Fin N,rX N j a)) (fun j=>rX N j a) i
def reconstruct (ia:Slot (N+1)):Frame N:=cX N ia.2+relValue N ia.1 ia.2
def toFrame:Polys (N+1)→ₐ[ℂ]Frame N:=aeval (reconstruct N)
def fromFrame:Frame N→ₐ[ℂ]Polys (N+1):=
  aeval (Sum.elim (center N) (fun ja=>relative N ja.1 ja.2))
theorem toFrame_X (ia:Slot (N+1)):toFrame N (X ia)=reconstruct N ia:=aeval_X _ _
theorem fromFrame_cX (a:Fin 4):fromFrame N (cX N a)=center N a:=aeval_X _ _
theorem fromFrame_rX (j:Fin N) (a:Fin 4):fromFrame N (rX N j a)=relative N j a:=aeval_X _ _
theorem center_image (a:Fin 4):toFrame N (center N a)=cX N a:=by
  rw [center,map_mul,map_sum,show toFrame N (C ((N+1:ℂ)⁻¹))=C ((N+1:ℂ)⁻¹) from aeval_C _ _]
  simp only [toFrame,aeval_X,reconstruct]
  rw [Finset.sum_add_distrib]
  have E:(∑i:Fin (N+1),relValue N i a)=0:=by
    rw [Fin.sum_univ_succ]
    change -(∑j:Fin N,rX N j a)+(∑j:Fin N,rX N j a)=0
    exact neg_add_cancel _
  rw [E,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_eq_C_mul,←mul_assoc,←map_mul,Nat.cast_add,Nat.cast_one,
    inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero N : (N+1:ℂ)≠0),map_one,one_mul]
theorem relative_image (j:Fin N) (a:Fin 4):toFrame N (relative N j a)=rX N j a:=by
  rw [relative,map_sub,center_image,toFrame_X]
  change cX N a+rX N j a-cX N a=_
  ring
theorem from_relValue (i:Fin (N+1)) (a:Fin 4):
    fromFrame N (relValue N i a)=X (i,a)-center N a:=by
  cases i using Fin.cases with
  | zero=>
    change fromFrame N (-(∑j:Fin N,rX N j a))=_
    rw [map_neg,map_sum]
    simp_rw [fromFrame_rX]
    rw [show (∑j:Fin N,relative N j a)=(∑j:Fin N,X (j.succ,a))-∑j:Fin N,center N a by simp [relative,Finset.sum_sub_distrib],Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    have E:(N+1) • center N a=X ((0:Fin (N+1)),a)+∑j:Fin N,X (j.succ,a):=by
      rw [center,←Nat.cast_smul_eq_nsmul ℂ,smul_eq_C_mul,←mul_assoc,←map_mul,Nat.cast_add,Nat.cast_one,
        mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero N),map_one,one_mul,Fin.sum_univ_succ]
    have T:N • center N a+center N a=X ((0:Fin (N+1)),a)+∑j:Fin N,X (j.succ,a):=by
      simpa [add_nsmul,add_mul] using E
    calc
      _=(N • center N a+center N a)-((∑j:Fin N,X (j.succ,a))+center N a):=by abel
      _=_:=by rw [T];abel
  | succ j=>exact fromFrame_rX N j a
theorem left_inverse:Function.LeftInverse (fromFrame N) (toFrame N):=by
  have E:(fromFrame N).comp (toFrame N)=AlgHom.id ℂ (Polys (N+1)):=by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,a⟩
    rw [AlgHom.comp_apply,AlgHom.id_apply,toFrame_X,reconstruct,map_add,from_relValue,fromFrame_cX]
    ring
  exact fun F=>DFunLike.congr_fun E F
theorem right_inverse:Function.RightInverse (fromFrame N) (toFrame N):=by
  have E:(toFrame N).comp (fromFrame N)=AlgHom.id ℂ (Frame N):=by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl a=>
      rw [AlgHom.comp_apply,AlgHom.id_apply,show X (Sum.inl a)=cX N a from rfl,fromFrame_cX,center_image]
    | inr ja=>
      rcases ja with ⟨j,a⟩
      rw [AlgHom.comp_apply,AlgHom.id_apply,show X (Sum.inr (j,a))=rX N j a from rfl,fromFrame_rX,relative_image]
  exact fun F=>DFunLike.congr_fun E F
def centerRelativeEquiv:Polys (N+1)≃ₐ[ℂ]Frame N:=
  AlgEquiv.ofAlgHom (toFrame N) (fromFrame N)
    (AlgHom.ext (right_inverse N)) (AlgHom.ext (left_inverse N))
theorem center_fixed (π:Equiv.Perm (Fin (N+1))) (a:Fin 4):
    rename (permuteSlots π) (center N a)=center N a:=by
  rw [center,map_mul,rename_C,map_sum]
  congr 1
  simp only [rename_X]
  exact Equiv.sum_comp π (fun i=>X (i,a))
def frameAction (π:Equiv.Perm (Fin (N+1))):Frame N→ₐ[ℂ]Frame N:=
  aeval (Sum.elim (cX N) (fun ja=>relValue N (π ja.1.succ) ja.2))
theorem frame_cX (π:Equiv.Perm (Fin (N+1))) (a:Fin 4):frameAction N π (cX N a)=cX N a:=aeval_X _ _
theorem frame_rX (π:Equiv.Perm (Fin (N+1))) (j:Fin N) (a:Fin 4):frameAction N π (rX N j a)=relValue N (π j.succ) a:=aeval_X _ _
theorem frame_intertwines (π:Equiv.Perm (Fin (N+1))):
    (toFrame N).comp (rename (permuteSlots π))=(frameAction N π).comp (toFrame N):=by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,a⟩
  rw [AlgHom.comp_apply,AlgHom.comp_apply,rename_X,toFrame_X,toFrame_X]
  change reconstruct N (π i,a)=frameAction N π (reconstruct N (i,a))
  rw [reconstruct,reconstruct,map_add,frame_cX]
  congr 1
  cases i using Fin.cases with
  | succ j=>exact (frame_rX N π j a).symm
  | zero=>
    change relValue N (π 0) a=frameAction N π (-(∑j:Fin N,rX N j a))
    rw [map_neg,map_sum]
    simp_rw [frame_rX]
    have Z:(∑i:Fin (N+1),relValue N i a)=0:=by
      rw [Fin.sum_univ_succ]
      change -(∑j:Fin N,rX N j a)+(∑j:Fin N,rX N j a)=0
      abel
    have E:=Equiv.sum_comp π (fun i=>relValue N i a)
    rw [Z,Fin.sum_univ_succ] at E
    exact eq_neg_of_add_eq_zero_left E
end AdS4CFT3.D4FluxActualCenterRelativeCoordinates
#print axioms AdS4CFT3.D4FluxActualCenterRelativeCoordinates.centerRelativeEquiv
#print axioms AdS4CFT3.D4FluxActualCenterRelativeCoordinates.frame_intertwines
