import AdS4CFT3.D4FluxActualTensorHopfOrthogonal
import AdS4CFT3.D4FluxActualTensorVectorHarmonic

/-! # Actual Cartesian tensor contractions intertwine the Hopf action

Normal contractions transform by coordinate multiplication,
and divergences by the polynomial chain rule and the
orthogonal coframe. These are the actual polynomial
intertwiners that will transfer ordinary exact sequences to
the finite charge subspaces. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHopfContractions
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualFormHopfPullback (polyRotate polyRotate_C)
open D4FluxActualTensorHighestHopfCharacter (rotEntry vTurn tensorTurn)
open D4FluxActualTensorHopfCoordinate
open D4FluxActualTensorHopfOrthogonal
open MvPolynomial

def R (t:ℝ) (i a:Axis):P:=C (rotEntry t i a)
theorem contract (t:ℝ) (a b:Axis) :
    (∑i:Axis,R t i a*R t i b)=if a=b then 1 else 0:=by
  simp only [R,←map_mul,←map_sum,column_orthogonal]
  split_ifs <;>simp
theorem contract_pair (t:ℝ) (F:Axis→Axis→P):
    (∑i:Axis,∑a:Axis,∑b:Axis,R t i a*R t i b*F a b)=∑a:Axis,F a a:=by
  rw [Finset.sum_comm]
  congr 1
  funext a
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,contract]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h;simp [Ne.symm h]
  · simp
theorem scalar_normal_equiv (t:ℝ) (v:VecField):
    vN (vTurn t v)=polyRotate t (vN v):=by
  simp only [vN,vTurn,R,map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [rot_polynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem scalar_div_equiv (t:ℝ) (v:VecField):
    vD (vTurn t v)=polyRotate t (vD v):=by
  simp only [vD,vTurn,map_sum,pderiv_C_mul,polynomial_chain,Finset.mul_sum]
  rw [←contract_pair t (fun a b=>polyRotate t (pderiv b (v a)))]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  simp only [R,mul_assoc]
theorem tensor_trace_equiv (t:ℝ) (T:Field):
    traceField (tensorTurn t T)=polyRotate t (traceField T):=by
  simp only [traceField,tensorTurn,map_sum,map_mul]
  exact contract_pair t (fun a b=>polyRotate t (T (a,b)))
theorem tensor_normal_equiv (t:ℝ) (T:Field) (j:Axis):
    normal (tensorTurn t T) j=vTurn t (fun a=>normal T a) j:=by
  simp only [normal,tensorTurn,vTurn,map_sum,map_mul,Finset.mul_sum]
  trans ∑b:Axis,∑a:Axis,∑i:Axis,R t j b*(R t i a*X i)*polyRotate t (T (a,b))
  · calc
      _=∑a:Axis,∑i:Axis,∑b:Axis,X i*(C (rotEntry t i a*rotEntry t j b)*polyRotate t (T (a,b))):=by
        rw [Finset.sum_comm]
        simp only [map_mul]
      _=∑a:Axis,∑b:Axis,∑i:Axis,X i*(C (rotEntry t i a*rotEntry t j b)*polyRotate t (T (a,b))):=by
        apply Finset.sum_congr rfl;intro a _
        rw [Finset.sum_comm]
      _=∑b:Axis,∑a:Axis,∑i:Axis,R t j b*(R t i a*X i)*polyRotate t (T (a,b)):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro a _
        apply Finset.sum_congr rfl;intro b _
        apply Finset.sum_congr rfl;intro i _
        unfold R
        simp only [map_mul]
        ring
  · apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [rot_polynomial]
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold R
    ring
theorem tensor_sym_equiv (t:ℝ) {T:Field} (h:symmetric T):symmetric (tensorTurn t T):=by
  intro i j
  unfold tensorTurn
  conv_rhs=>rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  rw [h a b,mul_comm (rotEntry t i a)]
end D4FluxActualTensorHopfContractions
#print axioms AdS4CFT3.D4FluxActualTensorHopfContractions.scalar_div_equiv
#print axioms AdS4CFT3.D4FluxActualTensorHopfContractions.tensor_trace_equiv
