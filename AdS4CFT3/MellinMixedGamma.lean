import AdS4CFT3.MellinMixedExchange
/-! # Match the p=4 Mellin Witten numerator to the published Gamma weights
The finite-spin rational kernels are obtained from the p=4 supergravity
exchange summands. This module verifies both prefactors including π and 2. -/
namespace AdS4CFT3.MellinMixedGamma
open Real BallJacobi JacobiNorm MellinScalarTower
noncomputable section
theorem half_ne (m:ℕ):1/2-(m:ℝ)≠0:=by
  cases m with
  | zero=>norm_num
  | succ n=>push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem reflG (m:ℕ):Gamma (1/2-(m:ℝ))*rising (1/2) m=(-1)^m*sqrt π:=by
  induction m with
  | zero=>simpa [rising] using Gamma_one_half_eq
  | succ m ih=>
    rw [Nat.cast_succ,rising_succ_right,pow_succ]
    have E:Gamma (1/2-(m:ℝ))=(1/2-((m:ℝ)+1))*Gamma (1/2-((m:ℝ)+1)):=by
      rw [←Gamma_add_one (by have h:=half_ne (m+1);push_cast at h;exact h)];congr 1;ring
    rw [E] at ih;linear_combination -ih
theorem negsq (m:ℕ):Gamma (1/2-(m:ℝ))^2=π/(rising (1/2) m)^2:=by
  have e:=congrArg (fun v:ℝ=>v^2) (reflG m)
  have r:=rising_pos (show (0:ℝ)<1/2 by norm_num) m
  have s:((-1:ℝ)^m)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  simp only [mul_pow,s,sq_sqrt pi_nonneg,one_mul] at e
  apply (eq_div_iff (pow_ne_zero 2 r.ne')).2;exact e
theorem evenFact (m:ℕ):((2*m).factorial:ℝ)=4^m*(m.factorial:ℝ)*rising (1/2) m:=by
  induction m with
  | zero=>simp [rising]
  | succ m ih=>
    rw [show 2*(m+1)=2*m+2 by omega,Nat.factorial_succ (2*m+1),Nat.factorial_succ (2*m),Nat.factorial_succ m,rising_succ_right,pow_succ]
    push_cast;rw [ih];ring
theorem sWeight (m:ℕ):
    π*2^(2*m+5)*4/(Gamma (1/2-(m:ℝ))*Gamma (2*(m:ℝ)+2)*Gamma (3/2-(m:ℝ)))=
      128*weight m/(pole m*(1/2-(m:ℝ))):=by
  have g₁:Gamma (2*(m:ℝ)+2)=(2*(m:ℝ)+1)*((2*m).factorial:ℝ):=by
    have e:=Gamma_nat_eq_factorial (2*m+1);rw [Nat.factorial_succ] at e;push_cast at e;convert e using 1 <;>congr 1 <;>ring
  have g₂:Gamma (3/2-(m:ℝ))=(1/2-(m:ℝ))*Gamma (1/2-(m:ℝ)):=by
    rw [←Gamma_add_one (half_ne m)];congr 1;ring
  have den:Gamma (1/2-(m:ℝ))*Gamma (2*(m:ℝ)+2)*Gamma (3/2-(m:ℝ))=
      Gamma (1/2-(m:ℝ))^2*Gamma (2*(m:ℝ)+2)*(1/2-(m:ℝ)):=by rw [g₂];ring
  rw [den,negsq,g₁,evenFact,show (2:ℝ)^(2*m+5)=4^m*32 by rw [pow_add,pow_mul];norm_num]
  unfold weight pole
  have r:=rising_pos (show (0:ℝ)<1/2 by norm_num) m
  field_simp [pi_ne_zero,half_ne m,r.ne'] <;>ring
theorem tWeight (m:ℕ):
    π^2*(16*4)*Gamma 3/(Gamma (1/2-(m:ℝ))^2*Gamma ((m:ℝ)+1)*Gamma (3/2)*Gamma ((m:ℝ)+7/2))=
      2048*weight m/(pole m*(pole m+2)*(pole m+4)):=by
  have g:Gamma ((m:ℝ)+1/2)=rising (1/2) m*sqrt π:=by
    rw [rising_gamma (by norm_num),Gamma_one_half_eq,add_comm (1/2:ℝ)]
    field_simp [(sqrt_pos.mpr pi_pos).ne']
  have g₂:Gamma ((m:ℝ)+7/2)=((m:ℝ)+5/2)*(m+3/2)*(m+1/2)*Gamma (m+1/2):=by
    rw [show (m:ℝ)+7/2=m+5/2+1 by ring,Gamma_add_one (by positivity),
      show (m:ℝ)+5/2=m+3/2+1 by ring,Gamma_add_one (by positivity),
      show (m:ℝ)+3/2=m+1/2+1 by ring,Gamma_add_one (by positivity)];ring
  have gg:Gamma (3/2)=1/2*sqrt π:=by rw [show (3:ℝ)/2=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  have g₃:Gamma 3=2:=by convert Gamma_nat_eq_factorial 2 using 1 <;>norm_num
  rw [negsq,Gamma_nat_eq_factorial,g₂,g,gg,g₃];unfold weight pole
  have r:=rising_pos (show (0:ℝ)<1/2 by norm_num) m
  have ss:=sq_sqrt pi_nonneg;have sp:=sqrt_pos.mpr pi_pos
  generalize ev:sqrt π=v at ss sp ⊢
  rw [←ss];field_simp [r.ne'] <;>ring
#print axioms sWeight
#print axioms tWeight
end
end AdS4CFT3.MellinMixedGamma
