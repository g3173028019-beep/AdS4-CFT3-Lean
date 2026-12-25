import AdS4CFT3.D4FluxActualHaarIndividualPlaneScalarAction
import AdS4CFT3.D4FluxActualTensorCartanFieldCircles
import AdS4CFT3.D4FluxActualTensorHaarHopfAction

/-! # Actual tensor-valued Haar geometric rotation in each plane

Use the true round scalar L² base pullback and the actual
two real covariant slot matrices. This gives bounded linear
operators on the original physical tensor Haar Hilbert
space, not on a new representation-label space. The true
polynomial restriction intertwiner is exact. Genuine circle
and mutual commuting laws extend from actual dense
polynomial tensors by continuity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanHaarAction
open D4FluxActualHaarIndividualPlaneScalarAction (scalarGradeTurn physical_scalarRep_turn)
open D4FluxActualTensorCartanPlaneAction (planeEntry tensorPlaneTurn)
open D4FluxActualTensorCartanFieldCircles (tensorFour)
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualTensorHaarHopfAction (coordsCL extend_tensor_eq)
open D4FluxActualTensorPolynomialTT (Field)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxAmbientFormOscillator (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

def row (a:Fin 4) (t:ℝ) (ij:Idx):HT→L[ℂ]H 0:=
  ∑i:Axis,∑j:Axis,(planeEntry a t ij.1 i*planeEntry a t ij.2 j) •
    ((scalarGradeTurn a t).comp ((ContinuousLinearMap.proj (i,j)).comp coordsCL.toContinuousLinearMap))

def hPlaneTurn (a:Fin 4) (t:ℝ):HT→L[ℂ]HT:=
  coordsCL.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (row a t))

theorem hPlane_coordinate (a:Fin 4) (t:ℝ) (v:HT) (ij:Idx):
    coords (hPlaneTurn a t v) ij=∑i:Axis,∑j:Axis,(planeEntry a t ij.1 i*planeEntry a t ij.2 j) •
      scalarGradeTurn a t (coords v (i,j)):=by
  change coordsCL (coordsCL.symm (fun ij=>row a t ij v)) ij=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp [row,coordsCL,coords]

theorem actual_Haar_plane_intertwines (a:Fin 4) (t:ℝ) (T:Field):
    hPlaneTurn a t (tensorRep T)=tensorRep (tensorPlaneTurn a t T):=by
  apply coords.injective
  funext ij
  rw [hPlane_coordinate,tensor_coordinate]
  simp only [tensor_coordinate,physical_scalarRep_turn,tensorPlaneTurn,map_sum,←MvPolynomial.smul_eq_C_mul,map_smul]

theorem hPlane_zero (a:Fin 4):hPlaneTurn a 0=ContinuousLinearMap.id ℂ HT:=by
  apply extend_tensor_eq
  intro T
  rw [actual_Haar_plane_intertwines]
  change tensorRep ((tensorFour.plane a).turn 0 T)=tensorRep T
  rw [(tensorFour.plane a).zero]

theorem hPlane_add (a:Fin 4) (t s:ℝ):
    (hPlaneTurn a t).comp (hPlaneTurn a s)=hPlaneTurn a (t+s):=by
  apply extend_tensor_eq
  intro T
  simp only [ContinuousLinearMap.comp_apply,actual_Haar_plane_intertwines]
  change tensorRep ((tensorFour.plane a).turn t ((tensorFour.plane a).turn s T))=
    tensorRep ((tensorFour.plane a).turn (t+s) T)
  rw [(tensorFour.plane a).add]

theorem hPlane_period (a:Fin 4) (t:ℝ):hPlaneTurn a (t+2*Real.pi)=hPlaneTurn a t:=by
  apply extend_tensor_eq
  intro T
  simp only [actual_Haar_plane_intertwines]
  change tensorRep ((tensorFour.plane a).turn (t+2*Real.pi) T)=tensorRep ((tensorFour.plane a).turn t T)
  rw [(tensorFour.plane a).period]

theorem hPlane_commute (a b:Fin 4) (t s:ℝ):
    (hPlaneTurn a t).comp (hPlaneTurn b s)=(hPlaneTurn b s).comp (hPlaneTurn a t):=by
  apply extend_tensor_eq
  intro T
  simp only [ContinuousLinearMap.comp_apply,actual_Haar_plane_intertwines]
  change tensorRep ((tensorFour.plane a).turn t ((tensorFour.plane b).turn s T))=
    tensorRep ((tensorFour.plane b).turn s ((tensorFour.plane a).turn t T))
  rw [tensorFour.commute]

end D4FluxActualTensorCartanHaarAction
#print axioms AdS4CFT3.D4FluxActualTensorCartanHaarAction.actual_Haar_plane_intertwines
#print axioms AdS4CFT3.D4FluxActualTensorCartanHaarAction.hPlane_commute
