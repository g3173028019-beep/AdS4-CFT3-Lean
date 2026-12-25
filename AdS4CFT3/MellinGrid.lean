import AdS4CFT3.MellinShift
/-! # The exact normalized exchange tower on the even Ward sampling grid -/
namespace AdS4CFT3.MellinGrid
open Real MellinScalarTower MellinPole MellinSpin MellinShift
noncomputable section
def fn (s:ℂ):=F s/(π:ℂ)
theorem fzero : fn 0= -1/2 :=by
  have h:=closed (show (0:ℝ)<1 by norm_num)
  norm_num [Real.Gamma_one_half_eq,Real.sq_sqrt pi_pos.le] at h
  rw [fn,h]
  have hh:=congrArg Complex.ofReal (Real.mul_self_sqrt pi_pos.le)
  push_cast at hh ⊢;field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
  linear_combination -hh
theorem negative (m:ℕ) : fn (-2*(m:ℂ))= -(weight m:ℂ)/2 :=by
  induction m with
  | zero=>simp [fzero,MellinNormalization.weightzero]
  | succ m ih=>
    have H:=recurrence (regularEven (-(m:ℤ)))
    push_cast at H
    have rep:2*(-(m:ℂ))= -2*(m:ℂ):=by ring
    rw [rep,show -2*(m:ℂ)-2= -2*((m:ℂ)+1) by ring] at H
    have HF: -2*((m:ℂ)+1)*fn (-2*((m:ℂ)+1))=(-2*(m:ℂ)-1)*fn (-2*(m:ℂ)):=by
      unfold fn;rw [←mul_div_assoc,←mul_div_assoc,H]
    rw [ih] at HF
    have hn:(m:ℂ)+1≠0:=by exact_mod_cast (show (m:ℝ)+1≠0 by positivity)
    rw [weight_step];push_cast
    apply mul_left_cancel₀ (a:= -2*((m:ℂ)+1)) (mul_ne_zero (by norm_num) hn)
    rw [HF];field_simp [hn];ring
theorem positive (m:ℕ) : fn (2*((m:ℂ)+1))=0:=by rw [fn,even_zero,zero_div]
theorem ep4 : fn 4=0:=by norm_num at *;convert positive 1 using 1 <;>norm_num
theorem ep6 : fn 6=0:=by norm_num at *;convert positive 2 using 1 <;>norm_num
theorem ep8 : fn 8=0:=by norm_num at *;convert positive 3 using 1 <;>norm_num
theorem ep10 : fn 10=0:=by norm_num at *;convert positive 4 using 1 <;>norm_num
theorem ep12 : fn 12=0:=by norm_num at *;convert positive 5 using 1 <;>norm_num
theorem en8 : fn (-8)= -35/256 :=by
  have h:=negative 4;norm_num [weight,BallJacobi.rising,Finset.prod_range_succ,Nat.factorial_succ] at h;simpa only [neg_div] using h
theorem en10 : fn (-10)= -63/512 :=by
  have h:=negative 5;norm_num [weight,BallJacobi.rising,Finset.prod_range_succ,Nat.factorial_succ] at h;simpa only [neg_div] using h
theorem en12 : fn (-12)= -231/2048 :=by
  have h:=negative 6;norm_num [weight,BallJacobi.rising,Finset.prod_range_succ,Nat.factorial_succ] at h;simpa only [neg_div] using h
theorem en14 : fn (-14)= -429/4096 :=by
  have h:=negative 7;norm_num [weight,BallJacobi.rising,Finset.prod_range_succ,Nat.factorial_succ] at h;simpa only [neg_div] using h
#print axioms negative
end
end AdS4CFT3.MellinGrid
