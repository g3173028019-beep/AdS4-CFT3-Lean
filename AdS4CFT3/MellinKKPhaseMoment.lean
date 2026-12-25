import AdS4CFT3.MellinKKPhaseSphere
import AdS4CFT3.MellinKKPhasePhysical
/-! The limiting KK density and the true S⁹ projection have identical
moments of every order in the squared internal momentum fraction. -/
namespace AdS4CFT3.MellinKKPhaseMoment
open MellinKKPhaseSphere MellinKKPhaseLimit Real Set MeasureTheory
noncomputable section
def K:ℝ:=256/(5*π)
def density (r:ℝ):ℝ:=r^6*sqrt (1-r^2)
def moment (d:ℕ):ℝ:=∫r in (0:ℝ)..1,density r*(r^2)^d
theorem beta (d:ℕ):moment d=Gamma ((d:ℝ)+7/2)*Gamma (3/2)/(2*Gamma ((d:ℝ)+5)):=by
  let g:=fun t:ℝ=>t^((d:ℝ)+5/2)*sqrt (1-t)
  have b:(∫t in (0:ℝ)..1,g t)=Gamma ((d:ℝ)+7/2)*Gamma (3/2)/Gamma ((d:ℝ)+5):=by
    have z:=JacobiNorm.beta_integral (u:=(d:ℝ)+7/2) (v:=3/2) (by positivity) (by norm_num)
    simpa only [g,show (d:ℝ)+7/2-1=d+5/2 by ring,show (3/2:ℝ)-1=1/2 by norm_num,
      ←sqrt_eq_rpow,show (d:ℝ)+7/2+3/2=d+5 by ring] using z
  have chg:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1) (f:=fun r:ℝ=>r^2)
    (f':=fun r:ℝ=>2*r) (g:=g) (by intro r _;convert (hasDerivAt_pow 2 r) using 1 <;>norm_num)
    (by fun_prop) ((continuous_rpow_const (by positivity:0≤(d:ℝ)+5/2)).mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  norm_num only [zero_pow (by decide:2≠0),one_pow] at chg
  have subst:(∫r in (0:ℝ)..1,(g ∘ (fun z:ℝ=>z^2)) r*(2*r))=2*moment d:=by
    unfold moment;rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro r hr
    have h:r∈Icc (0:ℝ) 1:=by simpa using hr
    have v:(r^2)^((d:ℝ)+5/2)=r^(2*d+5):=by
      rw [←Real.rpow_two,←Real.rpow_mul h.1,←Real.rpow_natCast]
      congr 1;push_cast;ring
    simp only [Function.comp_apply,g,v,density,pow_add,←pow_mul];ring
  rw [subst,b] at chg;linear_combination chg/2
theorem matching (d:ℕ):mass d=mass 0*K*moment d:=by
  have z:=all_moments d
  have g7:Gamma (7/2)=15/8*sqrt π:=by
    rw [MellinEvenKKR4Physical.gh 3 (by norm_num)]
    norm_num [MellinTwistFourOPE.hf,Nat.doubleFactorial,Nat.factorial]
  have g3:Gamma (3/2)=1/2*sqrt π:=by
    rw [MellinEvenKKR4Physical.gh 1 (by norm_num)]
    norm_num [MellinTwistFourOPE.hf,Nat.doubleFactorial,Nat.factorial]
  have g5:Gamma 5=24:=by convert! Gamma_nat_eq_factorial 4 using 1 <;>norm_num
  have normal:Gamma 5=K/2*Gamma (7/2)*Gamma (3/2):=by
    rw [g5,g7,g3];unfold K;field_simp [pi_pos.ne'];nlinarith [sq_sqrt pi_pos.le]
  rw [beta]
  apply mul_right_cancel₀ (b:=Gamma ((d:ℝ)+5)*Gamma (7/2)) (mul_ne_zero (Gamma_pos_of_pos (by positivity)).ne'
    (Gamma_pos_of_pos (by norm_num)).ne')
  rw [←mul_assoc,z,normal];field_simp [(Gamma_pos_of_pos (by positivity : 0<(d:ℝ)+5)).ne'] <;>ring
#print axioms matching
end
end AdS4CFT3.MellinKKPhaseMoment
