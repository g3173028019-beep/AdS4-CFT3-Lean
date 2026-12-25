import AdS4CFT3.D4FluxActualTensorNullHighestMode
import AdS4CFT3.D4FluxActualFormHopfPullback

/-! # Actual Hopf pullback of the explicit degree-two TT tensor mode

The genuine polynomial Hopf action substitutes the rotated base
coordinates and rotates both covariant tensor slots with the
same already checked coframe map. The totally isotropic
covectors u,v are the actual holomorphic null coframes at
the first two complex coordinates; both have weight +1,
as do their linear coordinate polynomials. Therefore their
actual tangential vector A_i has total weight +2, and the
genuine tensor square has weight +4. Since it is nonzero and
TT, its ordinary lens descent occurs exactly at levels
dividing four (unit twist m provided separately). No complete
rank of the tensor harmonic family is claimed from this
single explicit mode. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHighestHopfCharacter
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (Field)
open D4FluxActualTensorNullHighestMode (u v linear A wave actual_mode wave_nonzero)
open D4FluxActualNullCoframeTransform (Coframe nullCov nullX realCov evenAxis oddAxis null_even weight_even)
open D4FluxActualFormHopfPullback (covRotate covRotate_null polyRotate polyRotate_null polyRotate_C)
open D4FluxActualFormCircleCharacter (phase phase_add_charge deck_phase_iff angle)
open MvPolynomial

theorem u_cov:u=nullCov (evenAxis 0):=by
  funext a
  rw [show nullCov (evenAxis 0)=realCov (evenAxis 0)+Complex.I • realCov (oddAxis 0) from null_even realCov 0]
  fin_cases a <;>simp [u,realCov,D4FluxActualAmbientExteriorForms.basis,evenAxis,oddAxis,Fin.ofNat,Pi.single_apply]
theorem v_cov:v=nullCov (evenAxis 1):=by
  funext a
  rw [show nullCov (evenAxis 1)=realCov (evenAxis 1)+Complex.I • realCov (oddAxis 1) from null_even realCov 1]
  fin_cases a <;>simp [v,realCov,D4FluxActualAmbientExteriorForms.basis,evenAxis,oddAxis,Fin.ofNat,Pi.single_apply]
theorem u_linear:linear u=nullX (evenAxis 0):=by
  rw [show nullX (evenAxis 0)=X (evenAxis 0)+Complex.I • X (oddAxis 0) from null_even X 0]
  simp [linear,u,evenAxis,oddAxis,Fin.sum_univ_succ,Fin.ofNat,smul_eq_C_mul]
theorem v_linear:linear v=nullX (evenAxis 1):=by
  rw [show nullX (evenAxis 1)=X (evenAxis 1)+Complex.I • X (oddAxis 1) from null_even X 1]
  simp [linear,v,evenAxis,oddAxis,Fin.sum_univ_succ,Fin.ofNat,smul_eq_C_mul]
theorem cov_u (t:ℝ):covRotate t u=phase 1 t • u:=by rw [u_cov,covRotate_null,weight_even]
theorem cov_v (t:ℝ):covRotate t v=phase 1 t • v:=by rw [v_cov,covRotate_null,weight_even]
theorem poly_u (t:ℝ):polyRotate t (linear u)=phase 1 t • linear u:=by rw [u_linear,polyRotate_null,weight_even]
theorem poly_v (t:ℝ):polyRotate t (linear v)=phase 1 t • linear v:=by rw [v_linear,polyRotate_null,weight_even]

def rotEntry (t:ℝ) (i a:Axis):ℂ:=covRotate t (realCov a) i
def vTurn (t:ℝ) (F:Axis→P) (i:Axis):P:=∑a:Axis,C (rotEntry t i a)*polyRotate t (F a)
def tensorTurn (t:ℝ) (T:Field):Field:=fun ij=>
  ∑a:Axis,∑b:Axis,C (rotEntry t ij.1 a*rotEntry t ij.2 b)*polyRotate t (T (a,b))
theorem coframe_reconstruct (w:Coframe):∑a:Axis,w a • realCov a=w:=by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [realCov,D4FluxActualAmbientExteriorForms.basis]
  · intro j _ h;simp [realCov,D4FluxActualAmbientExteriorForms.basis,Pi.single_eq_of_ne (Ne.symm h)]
  · simp
theorem rot_sum (t:ℝ) (w:Coframe) (i:Axis):∑a:Axis,rotEntry t i a*w a=(covRotate t w) i:=by
  conv_rhs => rw [←coframe_reconstruct w]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rotEntry,mul_comm]
theorem simple_vTurn (t:ℝ) (w:Coframe) (f:P) (i:Axis):
    vTurn t (fun a=>C (w a)*f) i=C ((covRotate t w) i)*polyRotate t f:=by
  unfold vTurn
  simp only [map_mul,polyRotate_C]
  calc
    _ = (∑a:Axis,C (rotEntry t i a*w a))*polyRotate t f:=by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_mul,mul_assoc]
    _ = _:=by rw [←map_sum,rot_sum]
theorem vTurn_A (t:ℝ) (i:Axis):vTurn t A i=phase 2 t • A i:=by
  have E:vTurn t A i=vTurn t (fun a=>C (u a)*linear v) i-
      vTurn t (fun a=>C (v a)*linear u) i:=by
    simp [vTurn,A,map_sub,mul_sub,Finset.sum_sub_distrib]
  rw [E,simple_vTurn,simple_vTurn,cov_u,cov_v,poly_u,poly_v]
  simp only [Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,map_mul,A]
  have F:phase 1 t*phase 1 t=phase 2 t:=by rw [←phase_add_charge];norm_num
  rw [←F]
  simp only [map_mul]
  ring
theorem tensor_square_turn (t:ℝ) (F:Axis→P) (i j:Axis):
    tensorTurn t (fun ij=>F ij.1*F ij.2) (i,j)=vTurn t F i*vTurn t F j:=by
  simp only [tensorTurn,vTurn,map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro b _
  ring
theorem highest_character (t:ℝ):tensorTurn t wave=phase 4 t • wave:=by
  funext ij
  rcases ij with ⟨i,j⟩
  rw [show wave=(fun ij=>A ij.1*A ij.2) from rfl,tensor_square_turn,vTurn_A,vTurn_A]
  simp only [Pi.smul_apply,smul_eq_C_mul]
  have E:phase 2 t*phase 2 t=phase 4 t:=by rw [←phase_add_charge];norm_num
  rw [←E,map_mul]
  ring
theorem highest_deck {k:ℕ} (hk:0 < k) (m:ℤ):
    tensorTurn (angle k) wave=phase m (angle k) • wave↔(k:ℤ)∣4-m:=by
  rw [highest_character,←sub_eq_zero,←sub_smul]
  rw [smul_eq_zero]
  simp only [wave_nonzero,or_false,sub_eq_zero]
  exact deck_phase_iff hk 4 m
end D4FluxActualTensorHighestHopfCharacter
#print axioms AdS4CFT3.D4FluxActualTensorHighestHopfCharacter.highest_deck
