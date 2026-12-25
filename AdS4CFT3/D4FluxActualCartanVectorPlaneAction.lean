import AdS4CFT3.D4FluxActualCartanVectorPlaneCovector
import AdS4CFT3.D4FluxActualCartanOrdinaryFischerSpaces
import AdS4CFT3.D4FluxActualSpinVectorSlotCoordinates

/-! # Actual independent plane rotation of real Cartesian vector-spinor fields

The orbital and Clifford half-angle turn on the actual
polynomial spinor is combined with the literal real
single-plane covector matrix. This is the true linear Cartan
action on the eight Cartesian vector-spinor components.
Reading the genuine null coframe slots diagonalizes the
covector factor: each slot acquires precisely its own plane
orbital phase in addition to the true Spin action.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanVectorPlaneAction
open D4FluxActualCartanVectorPlaneCovector (planeCovTurn planeCov_null)
open D4FluxActualCartanOrdinaryFischerSpaces (planeAction_add planeAction_smul CartanCharge)
open D4FluxActualSpinPlaneCoefficientAction (planeAction)
open D4FluxActualSpinVectorSlotCoordinates (readSlots writeSlots read_write write_read)
open D4FluxActualNullCoframeTransform (Coframe realCov nullCov)
open D4FluxActualTensorHighestHopfCharacter (coframe_reconstruct)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def planeActionLin (a:Fin 4) (t:ℝ):F→ₗ[ℂ]F where
  toFun:=planeAction a t
  map_add':=planeAction_add a t
  map_smul' r f:=planeAction_smul a t r f

def planeSlotEntry (a:Fin 4) (t:ℝ) (j i:Axis):ℂ:=planeCovTurn a t (realCov i) j

def vectorPlaneTurn (a:Fin 4) (t:ℝ) (w:Axis→F):Axis→F:=
  fun j=>∑i:Axis,planeSlotEntry a t j i • planeAction a t (w i)

theorem plane_cov_sum (a:Fin 4) (t:ℝ) (w:Coframe) (j:Axis):
    (∑i:Axis,planeSlotEntry a t j i*w i)=planeCovTurn a t w j:=by
  conv_rhs=>rw [←coframe_reconstruct w]
  simp only [map_sum,map_smul,planeSlotEntry,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem pure_slot_turn (a:Fin 4) (t:ℝ) (i:Axis) (f:F) (j:Axis):
    vectorPlaneTurn a t (fun l=>nullCov i l • f) j=
      nullCov i j • (phase (slotPlaneWeight a i) t • planeAction a t f):=by
  unfold vectorPlaneTurn
  simp only [planeAction_smul,smul_smul]
  rw [←Finset.sum_smul,plane_cov_sum,planeCov_null]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (phase (slotPlaneWeight a i) t) (nullCov i j)]

theorem writeSlots_sum (w:Axis→F):
    writeSlots w=∑i:Axis,(fun j=>nullCov i j • w i):=by
  funext j
  rfl

def vectorPlaneLinear (a:Fin 4) (t:ℝ):(Axis→F)→ₗ[ℂ](Axis→F) where
  toFun:=vectorPlaneTurn a t
  map_add' u v:=by
    funext j
    simp only [vectorPlaneTurn,Pi.add_apply,planeAction_add,smul_add,Finset.sum_add_distrib]
  map_smul' r w:=by
    funext j
    simp only [vectorPlaneTurn,Pi.smul_apply,planeAction_smul,smul_comm _ r,Finset.smul_sum,RingHom.id_apply]

theorem write_plane_turn (a:Fin 4) (t:ℝ) (w:Axis→F):
    vectorPlaneTurn a t (writeSlots w)=writeSlots (fun i=>phase (slotPlaneWeight a i) t • planeAction a t (w i)):=by
  change vectorPlaneLinear a t (writeSlots w)=_
  rw [writeSlots_sum,map_sum,writeSlots_sum]
  funext j
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact pure_slot_turn a t i (w i) j

theorem read_plane_turn (a:Fin 4) (t:ℝ) (w:Axis→F):
    readSlots (vectorPlaneTurn a t w)=fun i=>phase (slotPlaneWeight a i) t • planeAction a t (readSlots w i):=by
  have E:=write_plane_turn a t (readSlots w)
  rw [write_read] at E
  rw [E,read_write]

end D4FluxActualCartanVectorPlaneAction
#print axioms AdS4CFT3.D4FluxActualCartanVectorPlaneAction.read_plane_turn
