import AdS4CFT3.MellinTwistFourAll
import AdS4CFT3.MellinDescendantWeights
/-! # All even spins, second-twist gravitational OPE averages
The source correlator fixes a weighted mean, not a diagonalization of the
mixing matrix. The two lower-twist contaminations are removed explicitly. -/
namespace AdS4CFT3.MellinTwistFourSpectrum
open Real MellinAllSpin MellinTwistFour MellinTwistFourAll MellinTwistFourOPE MellinDescendantWeights
noncomputable section
theorem rational (j:ℕ): -32*raw ((j:ℚ)+3)=q j*mean₄ j+p j*long₂ j-r j*long₂ (j+2):=by
  unfold raw q p r mean₄ long₂
  push_cast;rw [show 2*((j:ℚ)+3)-1=2*j+5 by ring];field_simp <;>ring
theorem extracted (j:ℕ)(hj:Even j): -32*block4 j=w j*a4 j*mean₄ j+d j*long₂ j-e j*long₂ (j+2):=by
  apply mul_left_cancel₀ (a:=N (j+3)) (N_ne _)
  calc
    _= -32*raw ((j:ℚ)+3):=by linear_combination -32*all_even j hj
    _= _:=by rw [rational,←first,←second,←third];ring
theorem positive (j:ℕ):0<w j ∧ 0<a4 j:=by
  have a (n:ℕ):0<hf n:=by unfold hf;positivity
  have a0:=a j;have a6:=a (j+6);have a2':=a (j+2)
  unfold w a4;dsimp only;constructor <;>positivity
/-- Physical input: standard normalized long-multiplet block decomposition
plus generalized-free total. Output: unique mixing-weighted mean at every
even spin. Neither the shape of the mixing matrix nor its eigenbasis enters. -/
theorem average {I:Type*}[Fintype I](j:ℕ)(hj:Even j)(a γ:I→ℝ)
    (free:∑ m,a m=(a4 j:ℝ))
    (ope:(-32:ℝ)*(block4 j:ℝ)=(w j:ℝ)*(∑ m,a m*γ m)+
      (d j:ℝ)*(long₂ j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ)):
    (∑ m,a m*γ m)/(∑ m,a m)=(mean₄ j:ℝ):=by
  have h:=congrArg (fun r:ℚ=>(r:ℝ)) (extracted j hj)
  push_cast at h
  rw [free];apply (div_eq_iff (by exact_mod_cast (positive j).2.ne')).2
  apply mul_left_cancel₀ (a:=(w j:ℝ)) (by exact_mod_cast (positive j).1.ne')
  linear_combination h-ope
/-- Independently the t=4 specialization of the ACR 2.23 digamma factor,
divided by the t=4 free OPE weight in their 2.14, has this exact value. -/
theorem acr (j:ℕ):
    (mean₄ j:ℂ)= -64*((2*(j:ℂ)^2+14*j+40)*
      (Complex.digamma ((j:ℂ)+7)-Complex.digamma ((j:ℂ)+1))-6*(2*j+7)):=by
  have d:=Complex.digamma_apply_add_nat (s:=(j:ℂ)+1) (by intro m h;have r:=congrArg Complex.re h;simp at r;linarith) 6
  norm_num [Finset.sum_range_succ] at d
  rw [show (j:ℂ)+7=j+1+6 by ring,d]
  unfold mean₄;push_cast
  have n (k:ℕ)(hk:0<k):((j:ℂ)+k)≠0:=by exact_mod_cast (by omega :j+k≠0)
  rw [show (j:ℂ)+1+1=j+2 by ring,show (j:ℂ)+1+2=j+3 by ring,show (j:ℂ)+1+3=j+4 by ring,show (j:ℂ)+1+4=j+5 by ring,show (j:ℂ)+1+5=j+6 by ring]
  have h1:(j:ℂ)+1≠0:=by simpa using n 1 (by decide)
  have h2:(j:ℂ)+2≠0:=by simpa using n 2 (by decide)
  have h3:(j:ℂ)+3≠0:=by simpa using n 3 (by decide)
  have h4:(j:ℂ)+4≠0:=by simpa using n 4 (by decide)
  have h5:(j:ℂ)+5≠0:=by simpa using n 5 (by decide)
  have h6:(j:ℂ)+6≠0:=by simpa using n 6 (by decide)
  field_simp [h1,h2,h3,h4,h5,h6] <;>ring
#print axioms average
#print axioms acr
end
end AdS4CFT3.MellinTwistFourSpectrum
