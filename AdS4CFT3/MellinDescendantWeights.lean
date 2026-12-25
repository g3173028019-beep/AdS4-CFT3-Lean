import AdS4CFT3.MellinTwistFourOPE
/-! # All-spin telescope of the superconformal descendant conversion factors
Every simplified rational function below is derived from the factorial/Gamma
normalizations; there is no spin-dependent fit. -/
namespace AdS4CFT3.MellinDescendantWeights
open Real MellinTwistFourOPE MellinAllSpin
noncomputable section
theorem hf_succ (j:ℕ):hf (j+1)=((j:ℚ)+1/2)*hf j:=by
  have a:=halfG (j+1);have b:=halfG j
  push_cast at a;rw [show (j:ℝ)+1+1/2=(j+1/2)+1 by ring,Gamma_add_one (by positivity),b] at a
  have e:(hf (j+1):ℝ)=((j:ℝ)+1/2)*(hf j:ℝ):=by
    apply mul_right_cancel₀ (b:=sqrt π) (sqrt_pos.mpr pi_pos).ne'
    linear_combination -a
  apply Rat.cast_injective (α:=ℝ);push_cast;exact e
theorem centralQ (j:ℕ):N j=(4:ℚ)^j*hf j/(j.factorial:ℚ):=by
  have h:=MellinLongSpectrum.central j;rw [halfG] at h
  have e:(N j:ℝ)*(j.factorial:ℝ)=(4:ℝ)^j*(hf j:ℝ):=by
    apply mul_right_cancel₀ (b:=sqrt π) (sqrt_pos.mpr pi_pos).ne'
    linear_combination h
  apply (eq_div_iff (by positivity)).2;exact_mod_cast e
def q (x:ℚ):ℚ:=(x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6)/(2*(2*x+3)*(2*x+5)*(2*x+7)^2*(2*x+9)*(2*x+11))
def p (x:ℚ):ℚ:=(x+1)*(x+2)*(x+3)*(x+4)^2*(3*x^2+25*x+46)/(3*(2*x+3)*(2*x+5)^2*(2*x+7)^2*(2*x+11))
def r (x:ℚ):ℚ:=(x+3)^2*(x+4)*(x+5)*(x+6)*(3*x^2+17*x+18)/(3*(2*x+3)*(2*x+7)^2*(2*x+9)^2*(2*x+11))
set_option maxHeartbeats 2600000 in
theorem first (j:ℕ):N (j+3)*w j*a4 j=q j:=by
  have f:(j.factorial:ℚ)≠0:=by positivity
  have a:0<hf j:=by unfold hf;positivity
  rw [centralQ];unfold w a4 q
  simp only [Nat.add_assoc, Nat.reduceAdd, hf_succ, Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
  field_simp [f,a.ne'] <;>ring
set_option maxHeartbeats 2600000 in
theorem second (j:ℕ):N (j+3)*d j=p j:=by
  have f:(j.factorial:ℚ)≠0:=by positivity
  have a:0<hf j:=by unfold hf;positivity
  rw [centralQ];unfold d a2 p
  simp only [Nat.add_assoc, Nat.reduceAdd, hf_succ, Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
  field_simp [f,a.ne'] <;>ring
set_option maxHeartbeats 2600000 in
theorem third (j:ℕ):N (j+3)*e j=r j:=by
  have f:(j.factorial:ℚ)≠0:=by positivity
  have a:0<hf j:=by unfold hf;positivity
  rw [centralQ];unfold e a2 r
  simp only [Nat.add_assoc, Nat.reduceAdd, hf_succ, Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
  field_simp [f,a.ne'] <;>ring
#print axioms third
end
end AdS4CFT3.MellinDescendantWeights
