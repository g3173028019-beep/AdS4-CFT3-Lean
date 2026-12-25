import AdS4CFT3.D4FluxActualHopfL2Rotation
import AdS4CFT3.D4FluxHopfLensCharacterOrbit
import AdS4CFT3.D4FluxHopfPhysicalHilbertBasis

/-! # The actual spin-vector Hopf action on angular L²

In the null vector basis the geometric pullback is accompanied by
the diagonal inverse-vector phase and the actual Fock spin phase.
This is a bounded group action on the true angular equivalence
classes of the eight Weyl spinor components, not merely a phase
assigned to algebraically counted polynomials. Conjugating by the
actual invertible U/V vector transform yields the Cartesian
physical Hilbert action. On polynomial restrictions the action
equals multiplication of every actual coefficient by its total
Hopf character, with all three parts of the charge included. -/
noncomputable section
namespace AdS4CFT3.D4FluxHopfHilbertSpinVectorAction
open D4FluxActualHopfChargeEvaluation (phase phase_time_add phase_time_zero phase_norm phase_ne)
open D4FluxActualHopfL2Rotation (turn turn_embed turn_add turn_period turn_zero pull)
open D4FluxHopfLensCharacterOrbit (angle deck_phase_iff rotatedPolynomial eval_rotated)
open D4FluxHopfPhysicalHilbertBasis (cartMap nullMap null_cart cart_null nullRep vector_intertwines back_intertwines)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxOrdinarySphereHilbertCore (Hilb project)
open D4FluxOrdinarySphereContinuousCore (evF)
open D4FluxWeakTTActualHilbertReduction (H hEquiv)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxRaritaHopfNullClifford (spinWeight vectorWeight)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_apply)
open D4FluxRaritaHopfVectorTransform (vectorLift back)
open D4FluxWeakTTModeTangency (vectorRep)

def spinEquiv:Hilb≃L[ℂ] (Ket→HilbScalar):=PiLp.continuousLinearEquiv 2 ℂ _
def vectorEquiv:H≃L[ℂ] (Axis→Hilb):=PiLp.continuousLinearEquiv 2 ℂ _
def spinAction (b:Bool) (a:Axis) (t:ℝ):Hilb→L[ℂ] Hilb:=
  spinEquiv.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi
    fun s=>phase (spinWeight b s+vectorWeight a) t •
      ((turn t).toContinuousLinearMap.comp (ContinuousLinearMap.proj s))).comp
        spinEquiv.toContinuousLinearMap)
def nullAction (b:Bool) (t:ℝ):H→L[ℂ] H:=
  vectorEquiv.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi
    fun a=>(spinAction b a t).comp (ContinuousLinearMap.proj a)).comp vectorEquiv.toContinuousLinearMap)
def cartAction (b:Bool) (t:ℝ):H→L[ℂ] H:=cartMap.comp ((nullAction b t).comp nullMap)
theorem action_component (b:Bool) (t:ℝ) (v:H) (a:Axis) (s:Ket):
    spinEquiv (hEquiv (nullAction b t v) a) s=
      phase (spinWeight b s+vectorWeight a) t • turn t (spinEquiv (hEquiv v a) s):=rfl
theorem null_zero (b:Bool) (v:H):nullAction b 0 v=v:=by
  apply hEquiv.injective
  funext a
  apply spinEquiv.injective
  funext s
  rw [action_component,phase_time_zero,turn_zero,one_smul]
theorem null_add (b:Bool) (t s:ℝ) (v:H):nullAction b t (nullAction b s v)=nullAction b (t+s) v:=by
  apply hEquiv.injective
  funext a
  apply spinEquiv.injective
  funext r
  rw [action_component,action_component,action_component,map_smul,turn_add,phase_time_add,smul_smul]
theorem phase_circle (q:ℤ):phase q (2*Real.pi)=1:=by
  have H:phase q (angle 1)=phase 0 (angle 1):=
    (deck_phase_iff (k:=1) (by decide) q 0).mpr (by norm_num)
  simpa [angle,D4FluxActualHopfChargeEvaluation.phase_zero] using H
theorem null_period (b:Bool) (t:ℝ) (v:H):nullAction b (t+2*Real.pi) v=nullAction b t v:=by
  apply hEquiv.injective
  funext a
  apply spinEquiv.injective
  funext s
  rw [action_component,action_component,phase_time_add,phase_circle,mul_one,turn_period]
theorem cart_zero (b:Bool) (v:H):cartAction b 0 v=v:=by
  change cartMap (nullAction b 0 (nullMap v))=v
  rw [null_zero,cart_null]
theorem cart_add (b:Bool) (t s:ℝ) (v:H):cartAction b t (cartAction b s v)=cartAction b (t+s) v:=by
  change cartMap (nullAction b t (nullMap (cartMap (nullAction b s (nullMap v)))))=_
  rw [null_cart,null_add]
  rfl
theorem cart_period (b:Bool) (t:ℝ) (v:H):cartAction b (t+2*Real.pi) v=cartAction b t v:=by
  change cartMap (nullAction b (t+2*Real.pi) (nullMap v))=_
  rw [null_period]
  rfl

theorem action_polynomial (b:Bool) (t:ℝ) (w:Axis→F):
    nullAction b t (nullRep b w)=nullRep b (fun a=>rotatedPolynomial a t (w a)):=by
  apply hEquiv.injective
  funext a
  apply spinEquiv.injective
  funext s
  rw [action_component]
  change phase (spinWeight b s+vectorWeight a) t •
      turn t (embed (evF (liftSubst (w a)) b s))=
    embed (evF (liftSubst (rotatedPolynomial a t (w a))) b s)
  rw [turn_embed,←map_smul]
  congr 1
  ext n
  exact (eval_rotated a t (w a) b s n).symm
theorem cart_polynomial (b:Bool) (t:ℝ) (w:Axis→F):
    cartAction b t (vectorRep b (vectorLift w))=
      vectorRep b (vectorLift (fun a=>rotatedPolynomial a t (w a))) :=by
  change cartMap (nullAction b t (nullMap (vectorRep b (vectorLift w))))=_
  rw [←vector_intertwines,null_cart,action_polynomial,vector_intertwines]
end D4FluxHopfHilbertSpinVectorAction
#print axioms AdS4CFT3.D4FluxHopfHilbertSpinVectorAction.cart_add
#print axioms AdS4CFT3.D4FluxHopfHilbertSpinVectorAction.cart_polynomial
