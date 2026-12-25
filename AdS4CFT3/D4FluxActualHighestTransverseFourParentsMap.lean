import AdS4CFT3.D4FluxActualHighestScalarPositiveRename
import AdS4CFT3.D4FluxActualFourVariableTangencyKoszul
import AdS4CFT3.D4FluxActualHighestSpinHaarEquivalence

/-! # Actual maximal transverse source maps into the checked four-variable kernel

Restrict the previously validated real monogenic Cartesian vector
kernel by its actual full vector/Fock null-charge condition.
The exact parent reconstruction reads four actual highest scalar
parents; the genuine null coordinate contraction is their
tangency condition. Rename these positive null variables into the
independent four-variable polynomial ring to obtain an actual
linear map to the independently checked tangent kernel. This
does not rely on any character dimension or an OLean for a deep
historical null-coefficient basis.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestTransverseFourParentsMap
open D4FluxActualHighestScalarPositiveRename (read4 actual_highest_read read4_multiply)
open D4FluxActualFourVariableTangencyRankCore (space space_mem tangent)
open D4FluxActualFourVariableTangencyKoszul (tangentKernel tangent_value)
open D4FluxActualHighestVectorSpinParents (readParent parent_properties parent_null_tangency)
open D4FluxActualHighestSpinHaarEquivalence (spinChargedSpace)
open D4FluxActualVectorSpinContinuousCharge (vectorCharged vector_charge_iff)
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged)
open D4FluxActualSpinVectorSlotCoordinates (readSlots readMono mono_read_formula)
open D4FluxActualTransverseRankFromScalarFischer (values MonoVector Kernel)
open D4FluxActualSpinNullCharacter (toNull)
open D4FluxActualNullCoframeTransform (evenAxis weight)
open D4FluxActualHighestSpinHopfEdge (topKet)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaActualPolynomialOps (P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def actualHighest (n:ℕ):Submodule ℂ (Kernel false n) where
  carrier:={w|∀i:Axis,totalCharged ((n:ℤ)+3-weight i) (readMono false n w.val i).val}
  zero_mem':=by intro i t c s;simp
  add_mem':=by
    intro u v hu hv i
    have H:(readMono false n (u+v).val i).val=
        (readMono false n u.val i).val+(readMono false n v.val i).val:=by
      change (readMono false n (u.val+v.val) i).val=_
      rw [map_add];rfl
    rw [H]
    exact (spinChargedSpace _).add_mem (hu i) (hv i)
  smul_mem':=by
    intro a u hu i
    have H:(readMono false n (a • u).val i).val=a • (readMono false n u.val i).val:=by
      change (readMono false n (a • u.val) i).val=_
      rw [map_smul];rfl
    rw [H]
    exact (spinChargedSpace _).smul_mem a (hu i)

theorem actualHighest_mem (n:ℕ) (w:Kernel false n):
    w∈actualHighest n↔vectorCharged ((n:ℤ)+3) (values false n w.val):=by
  rw [vector_charge_iff]
  constructor
  · intro H i
    rw [←mono_read_formula]
    exact H i
  · intro H i
    change totalCharged ((n:ℤ)+3-weight i) (values false n (readMono false n w.val) i)
    rw [mono_read_formula]
    exact H i

theorem readParent_add (n:ℕ) (u v:MonoVector false n) (a:Fin 4):
    readParent n (u+v) a=readParent n u a+readParent n v a:=by
  unfold readParent
  simp only [←mono_read_formula,values,map_add,Pi.add_apply,Submodule.coe_add]

theorem readParent_smul (n:ℕ) (r:ℂ) (u:MonoVector false n) (a:Fin 4):
    readParent n (r • u) a=r • readParent n u a:=by
  unfold readParent
  simp only [←mono_read_formula,values,map_smul,Pi.smul_apply,Submodule.coe_smul]

def readFour (n:ℕ):(actualHighest n)→ₗ[ℂ](Fin 4→space n) where
  toFun w a:=⟨read4 (readParent n w.val.val a),
    (space_mem _ _).mpr (actual_highest_read (parent_properties n w.val.val
      ((actualHighest_mem _ _).mp w.2) a).1)⟩
  map_add' u v:=by
    funext a
    apply Subtype.ext
    change read4 (readParent n (u.val.val+v.val.val) a)=_
    rw [readParent_add,map_add];rfl
  map_smul' r w:=by
    funext a
    apply Subtype.ext
    change read4 (readParent n (r • w.val.val) a)=_
    rw [readParent_smul,map_smul];rfl

theorem readFour_kernel (n:ℕ) (w:actualHighest n):tangent n (readFour n w)=0:=by
  apply Subtype.ext
  rw [tangent_value]
  change (∑a:Fin 4,MvPolynomial.X a*read4 (readParent n w.val.val a))=0
  have H:=parent_null_tangency n w.val ((actualHighest_mem _ _).mp w.2)
  have E:=congrArg read4 H
  rw [map_sum,map_zero] at E
  simpa only [read4_multiply] using E

def actualToFour (n:ℕ):actualHighest n→ₗ[ℂ]tangentKernel n where
  toFun w:=⟨readFour n w,readFour_kernel n w⟩
  map_add' u v:=Subtype.ext (map_add (readFour n) u v)
  map_smul' a u:=Subtype.ext (map_smul (readFour n) a u)

end D4FluxActualHighestTransverseFourParentsMap
#print axioms AdS4CFT3.D4FluxActualHighestTransverseFourParentsMap.actualToFour
