import AdS4CFT3.D4FluxActualTensorNullCoordinates

/-! # Genuine tensor Hopf character in null coordinates

Each pure covector pair contributes the sum of its two actual
null weights. Polynomial coefficients retain their true Hopf
character under coordinate substitution. The full tensor
rotation becomes the coefficientwise phase times scalar
polynomial pullback in the genuine invertible null coordinates.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorNullHopfCharacter
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (Field VecField)
open D4FluxActualNullCoframeTransform (Coframe nullCov weight)
open D4FluxActualFormHopfPullback (covRotate covRotate_null polyRotate polyRotate_C)
open D4FluxActualFormCircleCharacter (phase phase_add_charge)
open D4FluxActualTensorHighestHopfCharacter (rotEntry tensorTurn vTurn rot_sum simple_vTurn)
open D4FluxActualTensorNullCoordinates
open MvPolynomial

theorem simple_tensor_turn (t:ℝ) (w z:Coframe) (f:P) (i j:Axis):
    tensorTurn t (fun ab=>C (w ab.1*z ab.2)*f) (i,j)=
      C ((covRotate t w) i*(covRotate t z) j)*polyRotate t f:=by
  simp only [tensorTurn,map_mul,polyRotate_C]
  calc
    _=(∑a:Axis,∑b:Axis,C ((rotEntry t i a*w a)*(rotEntry t j b*z b)))*polyRotate t f:=by
      simp only [Finset.sum_mul,map_mul]
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro b _
      ring
    _=C ((∑a:Axis,rotEntry t i a*w a)*(∑b:Axis,rotEntry t j b*z b))*polyRotate t f:=by
      simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
      rw [Finset.sum_comm]
    _=_:=by rw [rot_sum,rot_sum,map_mul]
theorem pure_tensor_character (t:ℝ) (a b:Axis) (f:P) (i j:Axis):
    tensorTurn t (fun ij=>C (nullCov a ij.1*nullCov b ij.2)*f) (i,j)=
      C (nullCov a i*nullCov b j)*(phase (weight a+weight b) t • polyRotate t f):=by
  rw [simple_tensor_turn,covRotate_null,covRotate_null,phase_add_charge]
  simp only [Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,map_mul]
  ring
def pure (a b:Axis) (f:P):Field:=fun ij=>C (nullCov a ij.1*nullCov b ij.2)*f
theorem write_sum (T:Field):write T=∑a:Axis,∑b:Axis,pure a b (T (a,b)):=by
  funext ij
  rw [write_formula]
  simp [pure,Finset.sum_apply]
def tensorTurnLin (t:ℝ):Field→ₗ[ℂ]Field where
  toFun:=tensorTurn t
  map_add' T U:=by
    funext ij
    simp [tensorTurn,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' a T:=by
    funext ij
    simp [tensorTurn,map_smul,mul_smul_comm,←Finset.smul_sum]
theorem write_turn (t:ℝ) (T:Field):
    tensorTurn t (write T)=write (fun ij=>phase (weight ij.1+weight ij.2) t • polyRotate t (T ij)):=by
  change tensorTurnLin t (write T)=_
  rw [write_sum,map_sum]
  simp only [map_sum]
  rw [write_sum]
  funext ij
  rcases ij with ⟨i,j⟩
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  exact pure_tensor_character t a b (T (a,b)) i j
theorem read_turn (t:ℝ) (T:Field):
    read (tensorTurn t T)=fun ij=>phase (weight ij.1+weight ij.2) t • polyRotate t (read T ij):=by
  have E:=write_turn t (read T)
  rw [write_read] at E
  rw [E,read_write]

theorem pure_vector_character (t:ℝ) (a:Axis) (f:P) (i:Axis):
    vTurn t (fun j=>C (nullCov a j)*f) i=C (nullCov a i)*(phase (weight a) t • polyRotate t f):=by
  rw [simple_vTurn,covRotate_null]
  simp only [Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,map_mul]
  ring
def vPure (a:Axis) (f:P):VecField:=fun i=>C (nullCov a i)*f
theorem vwrite_sum (v:VecField):VWrite v=∑a:Axis,vPure a (v a):=by
  funext i
  simp [VWrite,vPure,Finset.sum_apply]
def vTurnLin (t:ℝ):VecField→ₗ[ℂ]VecField where
  toFun:=vTurn t
  map_add' v w:=by
    funext i
    simp [vTurn,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' a v:=by
    funext i
    simp [vTurn,map_smul,mul_smul_comm,←Finset.smul_sum]
theorem vwrite_turn (t:ℝ) (v:VecField):
    vTurn t (VWrite v)=VWrite (fun i=>phase (weight i) t • polyRotate t (v i)):=by
  change vTurnLin t (VWrite v)=_
  rw [vwrite_sum,map_sum,vwrite_sum]
  funext i
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun a _=>pure_vector_character t a (v a) i)
theorem vread_turn (t:ℝ) (v:VecField):
    VRead (vTurn t v)=fun i=>phase (weight i) t • polyRotate t (VRead v i):=by
  have E:=vwrite_turn t (VRead v)
  rw [VWrite_read] at E
  rw [E,VRead_write]
end D4FluxActualTensorNullHopfCharacter
#print axioms AdS4CFT3.D4FluxActualTensorNullHopfCharacter.read_turn
