import AdS4CFT3.MellinR4Support
/-! # R⁴ scalar shifts measured from one elastic and one inelastic contact
Coefficients are stripped by the common 2222 Wilson coefficient C. The
relative 2244 coefficient is 9C, fixed by the published 11d R⁴ matching
(ACR eq. 2.28), not by the lower-dimensional scalar spectrum. The absolute
Wilson coefficient and k dependence are named physical inputs. -/
namespace AdS4CFT3.MellinR4Data
open Real MellinR4Barnes MellinR4Support MellinTwistFourOPE MellinLongSpectrum
noncomputable section
def wilson (p k:ℝ):ℝ:=32*(2:ℝ)^(1/3:ℝ)*(p-1)*(p+1)*(p+3)*(p+5)/
  (3*(3:ℝ)^(2/3:ℝ)*π^(8/3:ℝ)*k^(2/3:ℝ)*Gamma (p/2))
theorem relative (k:ℝ):wilson 4 k=9*wilson 2 k:=by
  norm_num [wilson,Real.Gamma_two];ring
def low (j:ℕ):ℚ:=if j=0 then -192 else 0
def elastic (j:ℕ):ℚ:=if j=0 then -245760/77 else 0
def inelastic (j:ℕ):ℚ:=if j=0 then 245760/7 else 0
theorem matched (j:ℕ)(hj:Even j):
  conversion j*(low j:ℝ)=(raw .lead j:ℝ) ∧
  raw .elastic j=w j*elastic j+d j*low j-e j*low (j+2) ∧
  9*raw .mixed j=w j*inelastic j:=by
  by_cases e:j=0
  · subst j;rw [zeroes.1,zeroes.2.1,zeroes.2.2,MellinLongSpectrum.norm]
    norm_num [low,elastic,inelastic,w,d,a2,hf,MellinAllSpin.N,Nat.choose,Nat.factorial,Nat.doubleFactorial]
  · have e':j+2≠0:=by omega
    simp [low,elastic,inelastic,e,e',truncate _ j hj e]
theorem leading (j:ℕ)(hj:Even j)(γ:ℝ)(ode:conversion j*γ=(raw .lead j:ℝ)):γ=low j:=by
  have p:0<conversion j:=by rw [MellinLongSpectrum.norm];have n:0<MellinAllSpin.N (j+2):=by unfold MellinAllSpin.N;exact_mod_cast Nat.choose_pos (show j+2≤2*(j+2) by omega)
                            have n':0<(MellinAllSpin.N (j+2):ℝ):=by exact_mod_cast n
                            positivity
  exact mul_left_cancel₀ p.ne' (ode.trans (matched j hj).1.symm)
theorem extract (j:ℕ)(hj:Even j)(a b:ℝ)
    (same:(raw .elastic j:ℝ)=(w j:ℝ)*a+(d j:ℝ)*(low j:ℝ)-(e j:ℝ)*(low (j+2):ℝ))
    (other:9*(raw .mixed j:ℝ)=(w j:ℝ)*b):
    a=(elastic j:ℝ) ∧ b=(inelastic j:ℝ):=by
  have w':(w j:ℝ)≠0:=by exact_mod_cast (MellinTwistFourSpectrum.positive j).1.ne'
  have s:=congrArg (fun c:ℚ=>(c:ℝ)) (matched j hj).2.1;have t:=congrArg (fun c:ℚ=>(c:ℝ)) (matched j hj).2.2
  push_cast at s t
  constructor
  · apply mul_left_cancel₀ w';linear_combination s-same
  · apply mul_left_cancel₀ w';linear_combination t-other
#print axioms matched
#print axioms extract
end
end AdS4CFT3.MellinR4Data
