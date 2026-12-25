import AdS4CFT3.MellinNormalization
/-! # The exact complex two-unit recurrence of the physical Mellin tower
Subtracting shifted series leaves the beta moment at a=1. This gives a
global identity off the poles without assuming Gamma continuation, and
reduces all Ward shifts algebraically. -/
namespace AdS4CFT3.MellinShift
open Real MellinScalarTower MellinPole MellinSpin JacobiNorm
noncomputable section

theorem weight_step (m:ℕ):weight (m+1)=((m:ℝ)+1/2)/((m:ℝ)+1)*weight m :=by
  rw [weight,weight,rising_succ_right,Nat.factorial_succ];push_cast
  field_simp [show (m:ℝ)+1≠0 by positivity,show (m.factorial:ℝ)≠0 by positivity];ring

theorem telescopes : HasSum (fun m:ℕ=>(-(1/2:ℂ))*((weight m:ℂ)/(1+(m:ℂ)))) (-1) :=by
  have h:=beta_sum (show (0:ℝ)<1 by norm_num)
  have hγ:Gamma (1+1/2)=1/2*Gamma (1/2):=by rw [add_comm,Gamma_add_one (by norm_num)]
  rw [beta,hγ,Gamma_one,one_mul,show Gamma (1/2)/(1/2*Gamma (1/2))=(2:ℝ) by field_simp [(Gamma_pos_of_pos (show 0<(1/2:ℝ) by norm_num)).ne']] at h
  have hc:=Complex.hasSum_ofReal.mpr h
  simpa using hc.mul_left (-(1/2:ℂ))

theorem summand {s:ℂ} (hs:Regular s) (m:ℕ) :
    (s-1)*term s (m+1)-(s-2)*term (s-2) m=(-(1/2:ℂ))*((weight m:ℂ)/(1+(m:ℂ))) :=by
  have h : s-p (m+1)≠0:=sub_ne_zero.mpr (hs _)
  have he:p (m+1)=p m+2:=by unfold p pole;push_cast;ring
  have hm:(m:ℂ)+1≠0:=by exact_mod_cast (show (m:ℝ)+1≠0 by positivity)
  unfold term;change (s-1)*((weight (m+1):ℂ)/(s-p (m+1)))-(s-2)*((weight m:ℂ)/(s-2-p m))=_
  rw [show s-2-p m=s-p (m+1) by rw [he];ring,weight_step];push_cast
  rw [add_comm (1:ℂ)];field_simp [hm,h]
  unfold p pole;push_cast;ring

theorem recurrence {s:ℂ} (hs:Regular s) : (s-2)*F (s-2)=(s-1)*F s :=by
  have H₁:HasSum (fun m=>(s-1)*term s (m+1)) ((s-1)*(F s-term s 0)):=by
    have H:HasSum (fun m=>term s (m+1)) (F s-term s 0):=by
      have hh:=(summable s).hasSum
      simpa only [F,Finset.sum_range_one] using! (hasSum_nat_add_iff' 1).2 hh
    exact H.mul_left _
  have H₂:HasSum (fun m=>(s-2)*term (s-2) m) ((s-2)*F (s-2)):=(summable _).hasSum.mul_left _
  have HH:=(H₁.sub H₂).unique (telescopes.congr_fun (fun m=>summand hs m))
  have hn:s-1≠0:=by rw [←MellinNormalization.pzero];exact sub_ne_zero.mpr (hs 0)
  have e:(s-1)*term s 0=1:=by change (s-1)*((weight 0:ℂ)/(s-p 0))=1;rw [MellinNormalization.weightzero,MellinNormalization.pzero];push_cast;field_simp
  linear_combination -HH-e

theorem regularEven (q:ℤ):Regular (2*(q:ℂ)):=by
  intro m h
  change 2*(q:ℂ)=((2*(m:ℝ)+1:ℝ):ℂ) at h
  have h':2*q=2*(m:ℤ)+1:=by exact_mod_cast h
  omega

theorem downward {s:ℂ} (h:Regular s) (h₂:s-2≠0) : F (s-2)=(s-1)/(s-2)*F s :=by
  have :=recurrence h;field_simp [h₂];linear_combination this
theorem upward {s:ℂ} (h:Regular (s+2)) (h₁:s+1≠0) : F (s+2)=s/(s+1)*F s :=by
  have H:=recurrence h;rw [show s+2-2=s by ring,show s+2-1=s+1 by ring] at H
  field_simp [h₁];linear_combination -H

theorem even_zero (m:ℕ) : F (2*((m:ℂ)+1))=0 :=by
  induction m with
  | zero=>
    have h:=recurrence (regularEven 1);norm_num at h ⊢;exact h.symm
  | succ m ih=>
    have h:=recurrence (regularEven (m+2));push_cast at h ⊢
    rw [show 2*((m:ℂ)+2)-2=2*((m:ℂ)+1) by ring,ih, mul_zero] at h
    have hn:2*((m:ℂ)+2)-1≠0:=by exact_mod_cast (show 2*((m:ℝ)+2)-1≠0 by have:=Nat.cast_nonneg (α:=ℝ) m;linarith)
    simpa only [show (m:ℂ)+1+1=(m:ℂ)+2 by ring] using (mul_eq_zero.mp h.symm).resolve_left hn

#print axioms recurrence
#print axioms even_zero
end
end AdS4CFT3.MellinShift
