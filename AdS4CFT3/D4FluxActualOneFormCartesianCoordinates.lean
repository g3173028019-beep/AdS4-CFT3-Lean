import AdS4CFT3.D4FluxActualVectorSpinCoexactBridge
import AdS4CFT3.D4FluxActualHaarExteriorAdjoint

/-! # Exact actual Cartesian singleton coefficients of grade-one forms

The genuine original vector-to-one-form map is the sum of
actual exterior creation on grade-zero scalar components.
Creation on the vacuum is the literal exterior singleton
basis. Its inverse is the actual tensor coefficient at
that singleton; wrong-grade coefficients vanish by the
genuine exterior degree identity. This proves equivalence
with the original full grade-one polynomial form, not just
one inclusion of vector fields.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOneFormCartesianCoordinates
open D4FluxActualVectorSpinCoexactBridge (vectorForm form_degree)
open D4FluxActualTensorPolynomialTT (VecField scalarEmbed scalarEmbed_apply)
open D4FluxActualAmbientExteriorForms (P A Form actual right_tmul wA)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualExteriorBasisCreation (basis_empty basis_insert_min)
open D4FluxActualAmbientFormEvaluation (coeff reconstruct)
open D4FluxActualHaarExteriorAdjoint (coeff_tmul_basis)
open D4FluxActualHaarFormHilbertRestriction (wrong_coeff_zero)
open D4FluxAmbientFormOscillator (Axis degree)
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def readOne (T:Form):VecField:=fun i=>coeff ({i}:S) T

theorem actual_wedge_scalar_singleton (i:Axis) (f:P):
    actual.w i (scalarEmbed f)=f⊗ₜ[ℂ]exbasis ({i}:S):=by
  rw [scalarEmbed_apply]
  change D4FluxActualAmbientExteriorForms.right (wA i) (f⊗ₜ[ℂ](1:A))=_
  rw [right_tmul,←basis_empty,←basis_insert_min (by simp:∀j∈(∅:S),i<j)]
  rfl

theorem vectorForm_write (v:VecField):
    vectorForm v=∑i:Axis,v i⊗ₜ[ℂ]exbasis ({i}:S):=by
  unfold vectorForm
  simp only [actual_wedge_scalar_singleton]

theorem actual_readOne_write (v:VecField):readOne (vectorForm v)=v:=by
  funext i
  unfold readOne
  rw [vectorForm_write,map_sum]
  simp only [coeff_tmul_basis,Finset.singleton_inj]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ N;simp [N]
  · simp

theorem actual_write_readOne {T:Form} (D:degree actual T=(1:ℂ) • T):
    vectorForm (readOne T)=T:=by
  have E:∀s:S,coeff s (vectorForm (readOne T))=coeff s T:=by
    intro s
    by_cases h:s.card=1
    · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp h
      exact congrFun (actual_readOne_write (readOne T)) i
    · rw [wrong_coeff_zero (form_degree (readOne T)) h,wrong_coeff_zero D h]
  calc
    _=∑s:S,coeff s (vectorForm (readOne T))⊗ₜ[ℂ]exbasis s:=(reconstruct _).symm
    _=∑s:S,coeff s T⊗ₜ[ℂ]exbasis s:=Finset.sum_congr rfl (fun s _=>congrArg (fun f:P=>f⊗ₜ[ℂ]exbasis s) (E s))
    _=T:=reconstruct T

def vectorFormLin:VecField→ₗ[ℂ]Form where
  toFun:=vectorForm
  map_add' u v:=by simp only [vectorForm_write,Pi.add_apply,TensorProduct.add_tmul,Finset.sum_add_distrib]
  map_smul' r v:=by simp only [vectorForm_write,Pi.smul_apply,←TensorProduct.smul_tmul',←Finset.smul_sum,RingHom.id_apply]

def readOneLin:Form→ₗ[ℂ]VecField where
  toFun:=readOne
  map_add' T U:=by funext i;simp [readOne,map_add]
  map_smul' r T:=by funext i;simp [readOne,map_smul]

theorem vectorForm_injective:Function.Injective vectorForm:=by
  intro u v E
  simpa only [actual_readOne_write] using congrArg readOne E

end D4FluxActualOneFormCartesianCoordinates
#print axioms AdS4CFT3.D4FluxActualOneFormCartesianCoordinates.actual_write_readOne
