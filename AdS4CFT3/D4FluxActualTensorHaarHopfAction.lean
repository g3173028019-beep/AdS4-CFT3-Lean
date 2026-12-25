import AdS4CFT3.D4FluxActualTensorHopfGroup
import AdS4CFT3.D4FluxActualTensorHaarHarmonicLayers
import AdS4CFT3.D4FluxActualHaarFormCircleAction

/-! # Actual geometric tensor Hopf action on the Haar Hilbert space

The scalar coefficient action is the checked measure-preserving
base pullback. Two finite covariant matrix slots act on the
true 64-component Cartesian Haar Hilbert space, yielding a
bounded linear action. Its polynomial intertwiner is exact,
and the group and period laws follow from actual polynomial
harmonic density, not from an assumed tensor representation.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHaarHopfAction
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (Field scalarEmbed scalarEmbed_grade)
open D4FluxActualTensorHaarHarmonicLayers
open D4FluxActualTensorHighestHopfCharacter (rotEntry tensorTurn)
open D4FluxActualTensorHopfGroup (scalar_circle tensor_add tensor_zero tensor_period)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualHaarFormCircleAction (turn turn_restrict)
open D4FluxActualHaarFormHilbertRestriction (H)

def coordsCL:HT≃L[ℂ](Idx→H 0):=PiLp.continuousLinearEquiv 2 ℂ _
def row (t:ℝ) (ij:Idx):HT→L[ℂ] H 0:=
  ∑a:Axis,∑b:Axis,(rotEntry t ij.1 a*rotEntry t ij.2 b) •
    ((turn 0 t).comp ((ContinuousLinearMap.proj (a,b)).comp coordsCL.toContinuousLinearMap))
def hTurn (t:ℝ):HT→L[ℂ] HT:=coordsCL.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (row t))
theorem hTurn_coordinate (t:ℝ) (v:HT) (ij:Idx):
    coords (hTurn t v) ij=∑a:Axis,∑b:Axis,(rotEntry t ij.1 a*rotEntry t ij.2 b) •
      turn 0 t (coords v (a,b)):=by
  change coordsCL (coordsCL.symm (fun ij=>row t ij v)) ij=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp [row,coordsCL,coords]
theorem scalarRep_turn (t:ℝ) (f:P):turn 0 t (scalarRep f)=scalarRep (polyRotate t f):=by
  change turn 0 t (D4FluxActualHaarFormHilbertRestriction.restrict 0 (scalarEmbed f))=_
  rw [turn_restrict 0 t (by simpa using scalarEmbed_grade f),scalar_circle]
  rfl
theorem hTurn_repr (t:ℝ) (T:Field):hTurn t (tensorRep T)=tensorRep (tensorTurn t T):=by
  apply coords.injective
  funext ij
  rw [hTurn_coordinate,tensor_coordinate]
  simp only [tensor_coordinate,scalarRep_turn,tensorTurn,map_sum,←MvPolynomial.smul_eq_C_mul,map_smul]

theorem extend_tensor_eq (F G:HT→L[ℂ] HT) (h:∀T:Field,F (tensorRep T)=G (tensorRep T)):F=G:=by
  let S:Submodule ℂ HT:=LinearMap.ker (F.toLinearMap-G.toLinearMap)
  have Hclosed:IsClosed (S:Set HT):=by
    change IsClosed {v:HT|(F-G) v=0}
    exact isClosed_eq (F-G).continuous continuous_const
  have E:(⨆n:ℕ,tensorLayer n)≤S:=by
    apply iSup_le
    intro n v hv
    obtain ⟨T,hT,rfl⟩:=(tensorLayer_rep n v).mp hv
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h T))
  have Gtotal:(⊤:Submodule ℂ HT)≤S:=by
    rw [←tensor_total]
    exact Submodule.topologicalClosure_minimal _ E Hclosed
  apply ContinuousLinearMap.ext
  intro v
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (Gtotal (Submodule.mem_top : v∈(⊤:Submodule ℂ HT))) : F v-G v=0)
theorem hTurn_zero:hTurn 0=ContinuousLinearMap.id ℂ HT:=by
  apply extend_tensor_eq
  intro T
  rw [hTurn_repr,tensor_zero]
  rfl
theorem hTurn_add (t s:ℝ) (v:HT):hTurn t (hTurn s v)=hTurn (t+s) v:=by
  have E:(hTurn t).comp (hTurn s)=hTurn (t+s):=by
    apply extend_tensor_eq
    intro T
    simp only [ContinuousLinearMap.comp_apply,hTurn_repr,tensor_add]
  exact DFunLike.congr_fun E v
theorem hTurn_period (t:ℝ):hTurn (t+2*Real.pi)=hTurn t:=by
  apply extend_tensor_eq
  intro T
  rw [hTurn_repr,hTurn_repr,tensor_period]
end D4FluxActualTensorHaarHopfAction
#print axioms AdS4CFT3.D4FluxActualTensorHaarHopfAction.hTurn_repr
#print axioms AdS4CFT3.D4FluxActualTensorHaarHopfAction.hTurn_add
