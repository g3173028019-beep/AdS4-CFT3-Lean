import AdS4CFT3.D4FluxActualMonogenicDeckFischerRank
import AdS4CFT3.D4FluxActualTensorNullHopfCharacter
import AdS4CFT3.D4FluxActualTensorNullScalarWeights
import AdS4CFT3.D4FluxActualTransverseRankFromScalarFischer

/-! # Actual monogenic vector-spinor null-slot physical deck source

Reuse the genuine invertible vector null coframe of the
tensor Haar proof, now acting on each spinor polynomial
coefficient. These are actual changes of the ambient vector
slot, not a split into assumed multiplicities. Since the
ordinary monogenic subspace is linear, reading and writing
the vector slot preserve the genuine homogeneous Dirac
kernel. In this basis, the actual geometric vector turn is
diagonal with the additional weight of that slot, while Fock
spin lift contributes its independently checked phase.
The physical source thus consists of the actual shifted
ordinary monogenic sectors in all eight vector slots.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates
open D4FluxActualMonogenicDeckFischerRank (monoDeck monogenicMultiplicity exact_monogenic_deck_rank)
open D4FluxActualSpinHarmonicDeckRank (selectedField)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualTransverseRankFromScalarFischer (MonoVector values)
open D4FluxActualNullCoframeTransform (nullCov weight)
open D4FluxActualTensorNullCoordinates (dual VRead VWrite VRead_write VWrite_read)
open D4FluxActualTensorNullHopfCharacter (vread_turn)
open D4FluxActualTensorHighestHopfCharacter (vTurn)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualFormCircleCharacter (angle phase)
open D4FluxActualTensorChargeIsolation (phase_shift)
open D4FluxRaritaActualPolynomialOps (F P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

def readSlots (w:Axis→F) (i:Axis):F:=∑a:Axis,dual i a • w a
def writeSlots (w:Axis→F) (a:Axis):F:=∑i:Axis,nullCov i a • w i

theorem read_component (w:Axis→F) (i:Axis) (c:Bool) (s:Ket):
    readSlots w i c s=VRead (fun a=>w a c s) i:=by
  simp only [readSlots,VRead,Finset.sum_apply,Pi.smul_apply,smul_eq_C_mul]

theorem write_component (w:Axis→F) (a:Axis) (c:Bool) (s:Ket):
    writeSlots w a c s=VWrite (fun i=>w i c s) a:=by
  simp only [writeSlots,VWrite,Finset.sum_apply,Pi.smul_apply,smul_eq_C_mul]

theorem read_write (w:Axis→F):readSlots (writeSlots w)=w:=by
  funext i c s
  rw [read_component]
  simp_rw [write_component]
  exact congrFun (VRead_write (fun a=>w a c s)) i

theorem write_read (w:Axis→F):writeSlots (readSlots w)=w:=by
  funext i c s
  rw [write_component]
  simp_rw [read_component]
  exact congrFun (VWrite_read (fun a=>w a c s)) i

def writeMono (b:Bool) (p:ℕ):MonoVector b p→ₗ[ℂ]MonoVector b p where
  toFun w a:=∑i:Axis,nullCov i a • w i
  map_add' f g:=by funext a; simp [smul_add,Finset.sum_add_distrib]
  map_smul' r f:=by
    funext a
    simp only [Pi.smul_apply,Finset.smul_sum,smul_smul,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]

def readMono (b:Bool) (p:ℕ):MonoVector b p→ₗ[ℂ]MonoVector b p where
  toFun w i:=∑a:Axis,dual i a • w a
  map_add' f g:=by funext a; simp [smul_add,Finset.sum_add_distrib]
  map_smul' r f:=by
    funext a
    simp only [Pi.smul_apply,Finset.smul_sum,smul_smul,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]

theorem mono_read_formula (b:Bool) (p:ℕ) (w:MonoVector b p):
    values b p (readMono b p w)=readSlots (values b p w):=by
  funext i
  simp only [values,readMono,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Submodule.coe_smul,readSlots]

theorem mono_write_formula (b:Bool) (p:ℕ) (w:MonoVector b p):
    values b p (writeMono b p w)=writeSlots (values b p w):=by
  funext i
  simp only [values,writeMono,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sum,Submodule.coe_smul,writeSlots]

theorem mono_read_write (b:Bool) (p:ℕ) (w:MonoVector b p):
    readMono b p (writeMono b p w)=w:=by
  funext i
  apply Subtype.ext
  have E:values b p (readMono b p (writeMono b p w))=values b p w:=by
    rw [mono_read_formula,mono_write_formula,read_write]
  exact congrFun E i

theorem mono_write_read (b:Bool) (p:ℕ) (w:MonoVector b p):
    writeMono b p (readMono b p w)=w:=by
  funext i
  apply Subtype.ext
  have E:values b p (writeMono b p (readMono b p w))=values b p w:=by
    rw [mono_write_formula,mono_read_formula,write_read]
  exact congrFun E i

/-- The actual vector turn on the polynomial coefficients,
including the Fock spin phase in addition to the slot turn. -/
def spinVectorTurn (t:ℝ) (w:Axis→F) (a:Axis) (c:Bool) (s:Ket):P:=
  phase (fockWeight c s) t • vTurn t (fun i=>w i c s) a

def physicalVectorSelected (k:ℕ) (m:ℤ) (w:Axis→F):Prop:=
  spinVectorTurn (angle k) w=phase m (angle k) • w

theorem read_spin_turn (t:ℝ) (w:Axis→F) (i:Axis) (c:Bool) (s:Ket):
    readSlots (spinVectorTurn t w) i c s=
      phase (weight i+fockWeight c s) t • polyRotate t (readSlots w i c s):=by
  rw [read_component]
  change VRead (fun a=>phase (fockWeight c s) t • vTurn t (fun j=>w j c s) a) i=_
  have E:VRead (fun a=>phase (fockWeight c s) t • vTurn t (fun j=>w j c s) a) i=
      phase (fockWeight c s) t • VRead (vTurn t (fun j=>w j c s)) i:=by
    simp only [VRead,mul_smul_comm,Finset.smul_sum]
  rw [E,vread_turn,read_component,smul_smul,D4FluxActualFormCircleCharacter.phase_add_charge,mul_comm]

theorem readSlot_smul (r:ℂ) (w:Axis→F) (i:Axis):
    readSlots (r • w) i=r • readSlots w i:=by
  simp only [readSlots,Pi.smul_apply,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm]

theorem vector_selected_iff (k:ℕ) (m:ℤ) (w:Axis→F):
    physicalVectorSelected k m w↔∀i:Axis,selectedField k (m-weight i) (readSlots w i):=by
  constructor
  · intro E i c s
    have H:=congrArg (fun x:Axis→F=>readSlots x i c s) E
    rw [read_spin_turn,readSlot_smul,Pi.smul_apply,Pi.smul_apply] at H
    have Q:=(phase_shift (E:=P) (weight i+fockWeight c s) m (angle k) _ _).mp H
    simpa only [show m-(weight i+fockWeight c s)=m-weight i-fockWeight c s by ring] using Q
  · intro E
    unfold physicalVectorSelected
    have I:Function.Injective readSlots:=by
      intro v u H
      rw [←write_read v,←write_read u,H]
    apply I
    funext i c s
    rw [read_spin_turn,readSlot_smul,Pi.smul_apply,Pi.smul_apply]
    apply (phase_shift (E:=P) (weight i+fockWeight c s) m (angle k) _ _).mpr
    simpa only [show m-(weight i+fockWeight c s)=m-weight i-fockWeight c s by ring] using E i c s

abbrev SlotSource (b:Bool) (p k:ℕ) (m:ℤ):=
  ∀i:Axis,monoDeck b p k (m-weight i)

theorem source_rank (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ):
    Module.finrank ℂ (SlotSource b p k m)=
      ∑i:Axis,monogenicMultiplicity k (m-weight i) p b:=by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  exact exact_monogenic_deck_rank p b hk (m-weight i)

end D4FluxActualSpinVectorSlotCoordinates
#print axioms AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates.vector_selected_iff
#print axioms AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates.source_rank
