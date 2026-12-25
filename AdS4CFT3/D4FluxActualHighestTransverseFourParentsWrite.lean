import AdS4CFT3.D4FluxActualHighestTransverseFourParentsMap

/-! # Write the independent tangent kernel into the actual physical vector-spinor

Rename each homogeneous four-variable polynomial into the four
positive null coordinates. Each actual raised scalar parent has
the true maximal ordinary spinor lift with the fully occupied ket.
Use the inverse actual vector coframe to write them in the positive
vector slots and nothing in the negative slots. The independent
four-variable kernel equation becomes exactly the actual Cartesian
tangency condition via the previously proved genuine null
contraction. Thus the abstract polynomial kernel has an explicit
actual physical highest transverse vector-spinor map.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestTransverseFourParentsWrite
open D4FluxActualHighestTransverseFourParentsMap (actualHighest actualHighest_mem)
open D4FluxActualHighestScalarPositiveRename (include4 include_hom include_highest include4_multiply)
open D4FluxActualFourVariableTangencyRankCore (P4 space space_mem tangent)
open D4FluxActualFourVariableTangencyKoszul (tangentKernel tangent_value)
open D4FluxActualHighestSpinHopfEdge (highest_lift topKet)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged coefficient_character)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged vector_charge_iff)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots writeMono mono_write_formula mono_read_formula mono_read_write)
open D4FluxActualSpinVectorDeckTangency (tangency_null)
open D4FluxActualSpinNullCharacter (toCart)
open D4FluxActualSpinDeckDiracCovariance (lift_agrees)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values Kernel)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualNullCoframeTransform (weight positive evenAxis plane positive_even positive_odd plane_even)
open D4FluxActualScalarNullBidegreeCount (eo)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_apply)
open D4FluxRaritaHopfPolynomialProjection (nullTangent)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

def parentSpin (n:ℕ):space n→ₗ[ℂ]MS false n where
  toFun f:=⟨liftSubst (ketField false topKet (include4 f.val)),by
    have H:=(space_mem n f.val).mp f.2
    have T:=highest_lift n (include_hom H) (include_highest H)
    apply (MS_mem false n _).mpr
    exact ⟨T.1,by intro c J t;simp [lift_apply,ketField,J]⟩⟩
  map_add' f g:=by
    apply Subtype.ext
    change liftSubst (ketField false topKet (include4 (f.val+g.val)))=_
    rw [map_add]
    have E:ketField false topKet (include4 f.val+include4 g.val)=
        ketField false topKet (include4 f.val)+ketField false topKet (include4 g.val):=by
      funext c t
      by_cases H:c=false∧t=topKet <;>simp [ketField,H]
    rw [E,map_add];rfl
  map_smul' a f:=by
    apply Subtype.ext
    change liftSubst (ketField false topKet (include4 (a • f.val)))=_
    rw [map_smul]
    have E:ketField false topKet (a • include4 f.val)=a • ketField false topKet (include4 f.val):=by
      funext c t
      by_cases H:c=false∧t=topKet <;>simp [ketField,H]
    rw [E,map_smul];rfl

theorem parentSpin_charge (n:ℕ) (f:space n):totalCharged ((n:ℤ)+2) (parentSpin n f).val:=by
  have H:=(space_mem n f.val).mp f.2
  exact (coefficient_character _ _).mpr (highest_lift n (include_hom H) (include_highest H)).2

def fourSlots (n:ℕ):(Fin 4→space n)→ₗ[ℂ]MonoVector false n where
  toFun f i:=if positive i then parentSpin n (f (plane i)) else 0
  map_add' f g:=by funext i;by_cases H:positive i=true <;>simp [H]
  map_smul' a f:=by funext i;by_cases H:positive i=true <;>simp [H]

def writeFour (n:ℕ):(Fin 4→space n)→ₗ[ℂ]MonoVector false n:=
  (writeMono false n).comp (fourSlots n)

def fourNull (n:ℕ) (f:Fin 4→space n) (i:Axis):F:=
  if positive i then ketField false topKet (include4 (f (plane i)).val) else 0

theorem writeFour_values (n:ℕ) (f:Fin 4→space n):
    values false n (writeFour n f)=writeSlots (fun i=>toCart (fourNull n f i)):=by
  change values false n (writeMono false n (fourSlots n f))=_
  rw [mono_write_formula]
  apply congrArg writeSlots
  funext i
  change ((if positive i then parentSpin n (f (plane i)) else 0):MS false n).val=_
  by_cases J:positive i=true
  · rw [if_pos J,fourNull,if_pos J]
    exact lift_agrees _
  · rw [if_neg J,fourNull,if_neg J,map_zero]
    rfl

theorem fourSlots_charge (n:ℕ) (f:Fin 4→space n) (i:Axis):
    totalCharged ((n:ℤ)+3-weight i) (fourSlots n f i).val:=by
  by_cases H:positive i=true
  · have E:(n:ℤ)+3-weight i=(n:ℤ)+2:=by simp [weight,H];ring
    simpa only [fourSlots,LinearMap.coe_mk,AddHom.coe_mk,if_pos H,E] using parentSpin_charge n (f (plane i))
  · have E:(fourSlots n f i).val=0:=by simp [fourSlots,H]
    rw [E]
    intro t c s
    simp

theorem writeFour_charge (n:ℕ) (f:Fin 4→space n):
    vectorCharged ((n:ℤ)+3) (values false n (writeFour n f)):=by
  apply (vector_charge_iff _ _).mpr
  intro i
  rw [←mono_read_formula,writeFour,LinearMap.comp_apply,mono_read_write]
  exact fourSlots_charge n f i

theorem exact_four_null_tangent (n:ℕ) (f:Fin 4→space n):
    nullTangent (fourNull n f)=ketField false topKet (include4 (tangent n f).val):=by
  funext c t
  unfold nullTangent
  rw [←Equiv.sum_comp eo (fun i:Axis=>X i*fourNull n f i c t),Fintype.sum_sum_type]
  simp only [eo,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,fourNull,
    positive_even,positive_odd,if_true,Bool.false_eq_true,if_false,plane_even]
  by_cases H:c=false∧t=topKet
  · simp [ketField,H,tangent_value,include4_multiply,map_sum]
  · simp [ketField,H]

theorem writeFour_tangency (n:ℕ) (f:tangentKernel n):
    tangency actual (values false n (writeFour n f.val))=0:=by
  rw [writeFour_values,tangency_null,exact_four_null_tangent]
  have H:tangent n f.val=0:=f.2
  rw [H]
  change toCart (ketField false topKet (include4 0))=0
  rw [map_zero]
  have E:ketField false topKet (0:P)=0:=by funext c s;simp [ketField]
  rw [E,map_zero]

def actualFromFour (n:ℕ):tangentKernel n→ₗ[ℂ]actualHighest n where
  toFun f:=⟨⟨writeFour n f.val,Subtype.ext (writeFour_tangency n f)⟩,
    (actualHighest_mem n _).mpr (writeFour_charge n f.val)⟩
  map_add' f g:=Subtype.ext (Subtype.ext (map_add (writeFour n) f.val g.val))
  map_smul' a f:=Subtype.ext (Subtype.ext (map_smul (writeFour n) a f.val))

end D4FluxActualHighestTransverseFourParentsWrite
#print axioms AdS4CFT3.D4FluxActualHighestTransverseFourParentsWrite.actualFromFour
