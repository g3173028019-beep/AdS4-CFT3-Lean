import AdS4CFT3.MellinJet
/-! # The finite SL(2) anti-shadow polynomial is the terminating hypergeometric
Only k≤h is used; 0/0 beyond truncation is never assigned a physical meaning. -/
namespace AdS4CFT3.MellinHyperProjector
open MellinProjection MellinMackMoments Finset
noncomputable section
theorem neg_rise (h k:ℕ)(hk:k≤h):rise (-(h:ℂ)) k=(-1)^k*h.descFactorial k:=by
  induction k with
  | zero=>simp [rise]
  | succ k ih=>
    rw [rise,ih (by omega),Nat.descFactorial_succ,pow_succ]
    push_cast [Nat.cast_sub (by omega : k≤h)];ring
def hypCoeff (h k:ℕ):ℂ:=rise (-(h:ℂ)) k^2/(rise (-(2*(h:ℂ))) k*(k.factorial:ℂ))
theorem hyper (h k:ℕ)(hk:k≤h):hypCoeff h k*(-1)^k=(anti h k:ℂ):=by
  have hn:((-1:ℂ)^k)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have hf:(k.factorial:ℂ)≠0:=by exact_mod_cast k.factorial_ne_zero
  have hc:((2*h).choose k:ℂ)≠0:=by exact_mod_cast (Nat.choose_pos (by omega:k≤2*h)).ne'
  rw [hypCoeff,neg_rise h k hk,show 2*(h:ℂ)=((2*h:ℕ):ℂ) by push_cast;rfl,neg_rise (2*h) k (by omega)]
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,anti];push_cast
  field_simp [hf,hc];linear_combination (h.choose k:ℂ)^2*hn
theorem projector (h:ℕ)(w:ℂ):
    ∑ k∈range (h+1),hypCoeff h k*(-w)^k=∑ k∈range (h+1),(anti h k:ℂ)*w^k:=by
  apply sum_congr rfl;intro k hk
  rw [neg_pow w,←mul_assoc,hyper h k (by simpa using hk)]
#print axioms projector
end
end AdS4CFT3.MellinHyperProjector
