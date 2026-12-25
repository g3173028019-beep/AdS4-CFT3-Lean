import AdS4CFT3.MellinAllSpin
import AdS4CFT3.MellinJet
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Data.Nat.Choose.Central
/-! # The full even-spin leading-twist gravitational spectrum
Conventions: Chester, arXiv:1803.01379, and Alday–Chester–Raj,
arXiv:2107.10274, Eqs. 2.14, 2.23. The standard generalized-free superblock
weight is an explicit physical input. The interacting log coefficient, including
both crossed channels and its stress normalization, is computed independently. -/
namespace AdS4CFT3.MellinLongSpectrum
open Real MellinProjection MellinAllSpin
noncomputable section
/-- Leading-twist generalized-free OPE weight, the p=t=2 case of ACR 2.14. -/
def gfft (j:ℕ):ℝ:=
 let x:ℝ:=j
 π*(2*x+1)*Gamma (x+1)*Gamma (x+5)/(8*Gamma (x+9/2)*Gamma (x+3/2))
/-- Conversion from the spin-j long multiplet's shift to its Y11 descendant. -/
def conversion (j:ℕ):ℝ:=
 let x:ℝ:=j
 (Gamma (x+5/2)/(4^(j+4)*sqrt π*(j+2).factorial))*(gfft j/2)*
   (128*(1+x)^2*(2+x)^2/((1+2*x)*(3+2*x)^2*(5+2*x)))
/-- π² times the coefficient of the order 1/cT correction to the dimension. -/
def coefficient (x:ℝ):ℝ:=
 -256*(2*x+3)*(2*x+5)*(2*x+7)/((x+1)*(x+2)*(x+3)*(x+4))
theorem central (h:ℕ):(N h:ℝ)*sqrt π*(h.factorial:ℝ)=4^h*Gamma ((h:ℝ)+1/2):=by
  induction h with
  | zero=>norm_num [N,Real.Gamma_one_half_eq]
  | succ h ih=>
    have r:((h:ℝ)+1)*(N (h+1):ℝ)=2*(2*(h:ℝ)+1)*(N h:ℝ):=by
      unfold N;exact_mod_cast Nat.succ_mul_centralBinom_succ h
    rw [pow_succ,Nat.factorial_succ];push_cast
    rw [show (h:ℝ)+1+1/2=(h+1/2)+1 by ring, Real.Gamma_add_one (by positivity)]
    linear_combination sqrt π*(h.factorial:ℝ)*r+2*(2*(h:ℝ)+1)*ih
theorem norm (j:ℕ):conversion j=
    ((j:ℝ)+1)*(j+2)*(j+3)*(j+4)/
    ((N (j+2):ℝ)*(2*j+3)*(2*j+5)^2*(2*j+7)):=by
  let x:ℝ:=j; have h:0≤x:=by positivity
  have ng:=central (j+2)
  have ge:Gamma (x+5/2)=(x+3/2)*Gamma (x+3/2):=by
    rw [show x+5/2=(x+3/2)+1 by ring,Gamma_add_one (by positivity)]
  have gu:Gamma (x+9/2)=(x+7/2)*(x+5/2)*(x+3/2)*Gamma (x+3/2):=by
    rw [show x+9/2=(x+7/2)+1 by ring,Gamma_add_one (by positivity),
      show x+7/2=(x+5/2)+1 by ring,Gamma_add_one (by positivity)];rw [ge];ring
  have gf:Gamma (x+5)=(x+4)*(x+3)*(x+2)*(x+1)*(j.factorial:ℝ):=by
    rw [show x+5=(x+4)+1 by ring,Gamma_add_one (by positivity),
      show x+4=(x+3)+1 by ring,Gamma_add_one (by positivity),
      show x+3=(x+2)+1 by ring,Gamma_add_one (by positivity),
      show x+2=(x+1)+1 by ring,Gamma_add_one (by positivity)]
    dsimp [x];rw [Gamma_nat_eq_factorial];ring
  have ff:((j+2).factorial:ℝ)=(x+2)*(x+1)*(j.factorial:ℝ):=by simp [Nat.factorial_succ,x];ring
  have gg:Gamma (x+1)=(j.factorial:ℝ):=Gamma_nat_eq_factorial j
  have sqrtpos:0<sqrt π:=sqrt_pos.mpr pi_pos
  have nh:(N (j+2):ℝ)≠0:=by exact_mod_cast N_ne (j+2)
  have gam:0<Gamma (x+3/2):=Gamma_pos_of_pos (by positivity)
  have fac:0<(j.factorial:ℝ):=by positivity
  have co:(N (j+2):ℝ)=(4^(j+2)*((x+3/2)*Gamma (x+3/2)))/(sqrt π*((x+2)*(x+1)*(j.factorial:ℝ))):=by
    apply (eq_div_iff (by positivity)).2
    rw [←ge,←ff,mul_assoc] at *
    convert ng using 1 <;> dsimp [x] <;> push_cast <;> ring_nf
  change (Gamma (x+5/2)/(4^(j+4)*sqrt π*(j+2).factorial))*
    ((π*(2*x+1)*Gamma (x+1)*Gamma (x+5)/(8*Gamma (x+9/2)*Gamma (x+3/2)))/2)*
    (128*(1+x)^2*(2+x)^2/((1+2*x)*(3+2*x)^2*(5+2*x)))=
    (x+1)*(x+2)*(x+3)*(x+4)/((N (j+2):ℝ)*(2*x+3)*(2*x+5)^2*(2*x+7))
  rw [ge,gu,gf,gg,ff,co,show (4:ℝ)^(j+4)=4^(j+2)*16 by ring]
  have ss:=sq_sqrt pi_nonneg
  generalize ev:sqrt π=v at ss sqrtpos ⊢
  rw [←ss]
  field_simp <;> ring
/-- Identify the independently integrated gravitational amplitude with the strong-coupling
spectrum at any even spin. No tabulated anomalous dimension is used in this proof. -/
theorem match_spectrum (j:ℕ)(hj:Even j):
    conversion j*coefficient j= -32*(coeffBlock j:ℝ):=by
  rw [norm,closed j hj];unfold coefficient;push_cast
  have hn:(N (j+2):ℝ)≠0:=by exact_mod_cast N_ne (j+2)
  field_simp <;>ring
theorem unique (j:ℕ)(hj:Even j)(γ:ℝ)(h:conversion j*γ= -32*(coeffBlock j:ℝ)):
    γ=coefficient j:=by
  have n:N (j+2)>0:=by unfold N;exact_mod_cast Nat.choose_pos (show j+2≤2*(j+2) by omega)
  have r:0<conversion j:=by rw [norm];positivity
  exact mul_left_cancel₀ r.ne' (h.trans (match_spectrum j hj).symm)
/-- An independent form of the p=t=2 ACR 2.23 digamma expression; at twist two
there is no mixing. The four consecutive reciprocal terms are derived from ψ. -/
theorem acr (j:ℕ):
    (coefficient j:ℂ)= -64*((2*(j:ℂ)^2+10*j+18)*
      (Complex.digamma ((j:ℂ)+5)-Complex.digamma ((j:ℂ)+1))-4*(2*j+5)):=by
  have d:=Complex.digamma_apply_add_nat (s:=(j:ℂ)+1) (by intro m h;have r:=congrArg Complex.re h;simp at r;linarith) 4
  norm_num [Finset.sum_range_succ] at d
  rw [show (j:ℂ)+5=j+1+4 by ring,d]
  unfold coefficient;push_cast
  have n (k:ℕ)(hk:0<k):((j:ℂ)+k)≠0:=by exact_mod_cast (by omega :j+k≠0)
  rw [show (j:ℂ)+1+1=j+2 by ring,show (j:ℂ)+1+2=j+3 by ring,show (j:ℂ)+1+3=j+4 by ring]
  have u1:(j:ℂ)+1≠0:=by simpa using n 1 (by decide)
  have u2:(j:ℂ)+2≠0:=by simpa using n 2 (by decide)
  have u3:(j:ℂ)+3≠0:=by simpa using n 3 (by decide)
  have u4:(j:ℂ)+4≠0:=by simpa using n 4 (by decide)
  field_simp [u1,u2,u3,u4] <;>ring
#print axioms unique
#print axioms acr
end
end AdS4CFT3.MellinLongSpectrum
