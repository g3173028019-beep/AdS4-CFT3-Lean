import AdS4CFT3.MellinEvenKKWard
/-! # All KK thresholds of the actual mixed Gamma double pole

At twist 2+2n, the k-th even external correlator has an external double
pole iff k≤n. Its complete coefficient and U^(n+1) log U normalization
are computed by punctured complex limits, and are zero below threshold.
Thus the possible inelastic measurements at this twist form the finite
set k=0,...,n, with no supposition on their physical Wilson data. -/
namespace AdS4CFT3.MellinEvenKKPole
open Filter Set Real MellinEvenKKWard MellinDoublePole
open scoped Topology
noncomputable section
def Z (n:ℕ)(s:ℂ):=(p n-s)/2
def res (n:ℕ):ℂ:=(-1)^n/(n.factorial:ℂ)
def weight (k n:ℕ):ℂ:=if k≤n then 4*(-1)^k/((n.factorial:ℂ)*((n-k).factorial:ℂ)) else 0
theorem primary (n:ℕ):Tendsto (fun z:ℂ=>z*Complex.Gamma (z-n)) (𝓝[≠] 0) (𝓝 (res n)):=by
  induction n with
  | zero=>simpa [res] using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih=>
    have cont:ContinuousAt (fun z:ℂ=>z-((n+1:ℕ):ℂ)) 0:=by fun_prop
    have nz:(0:ℂ)-((n+1:ℕ):ℂ)≠0:=by push_cast;intro h;have z:=congrArg Complex.re h;norm_num at z;linarith [Nat.cast_nonneg (α:=ℝ) n]
    have t:=ih.div (cont.continuousWithinAt.tendsto (s:={(0:ℂ)}ᶜ)) nz
    have eq:res n/(0-((n+1:ℕ):ℂ))=res (n+1):=by
      simp only [res,pow_succ,Nat.factorial_succ,Nat.cast_mul,zero_sub,div_neg,div_div,mul_neg_one,neg_div];rw [mul_comm (n.factorial:ℂ)]
    rw [eq] at t;apply t.congr'
    filter_upwards [(cont.eventually_ne nz).filter_mono nhdsWithin_le_nhds] with z h
    change z*Complex.Gamma (z-n)/(z-(n+1:ℕ))=z*Complex.Gamma (z-(n+1:ℕ))
    rw [show z-(n:ℂ)=z-(n+1:ℕ)+1 by push_cast;ring,Complex.Gamma_add_one _ h]
    field_simp [h] <;>ring
theorem chart (n:ℕ):Tendsto (Z n) (𝓝[≠] (p n)) (𝓝[≠] 0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have c:ContinuousAt (Z n) (p n):=by unfold Z;fun_prop
    simpa [Z] using c.continuousWithinAt.tendsto (s:={p n}ᶜ)
  · filter_upwards [self_mem_nhdsWithin] with s h
    change Z n s≠0;intro e;apply (show s≠p n from h);unfold Z at e;linear_combination -2*e
theorem both (k n:ℕ):Tendsto
    (fun s:ℂ=>(s-p n)^2*Complex.Gamma (1-s/2)*Complex.Gamma (p k/2-s/2))
    (𝓝[≠] (p n)) (𝓝 (weight k n)):=by
  have f:= (primary n).comp (chart n)
  have e₀ (s:ℂ):Z n s-(n:ℂ)=1-s/2:=by unfold Z p;ring
  have e₁ (s:ℂ):s-p n= -2*Z n s:=by unfold Z;ring
  by_cases h:k≤n
  · have t:= (primary (n-k)).comp (chart n)
    have d (s:ℂ):Z n s-((n-k:ℕ):ℂ)=p k/2-s/2:=by unfold Z p;rw [Nat.cast_sub h];ring
    have H:=(tendsto_const_nhds (x:=(4:ℂ)) (f:=𝓝[≠] (p n))).mul (f.mul t)
    have sign:(-1:ℂ)^n*(-1)^(n-k)=(-1)^k:=by
      obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left,pow_add,mul_assoc,←mul_pow];simp
    have z:4*(res n*res (n-k))=weight k n:=by
      rw [weight,if_pos h,res,res,div_mul_div_comm,sign];ring
    apply (z ▸ H).congr';apply Eventually.of_forall;intro s
    change 4*((Z n s*Complex.Gamma (Z n s-n))*(Z n s*Complex.Gamma (Z n s-(n-k:ℕ))))=(s-p n)^2*Complex.Gamma (1-s/2)*Complex.Gamma (p k/2-s/2)
    rw [e₀,d,e₁];ring
  · have c:ContinuousAt (fun s:ℂ=>Complex.Gamma (p k/2-s/2)) (p n):=by
      apply (Complex.hasDerivAt_Gamma_of_re_pos ?_).continuousAt.comp (f:=fun s:ℂ=>p k/2-s/2) (by fun_prop)
      have cmp:(n:ℝ)<k:=by exact_mod_cast (Nat.lt_of_not_ge h)
      norm_num [p,Complex.div_re];linarith
    have hc:ContinuousAt (Z n) (p n):=by unfold Z;fun_prop
    have g:=((tendsto_const_nhds (x:=(4:ℂ)) (f:=𝓝[≠] (p n))).mul
      (hc.continuousWithinAt.tendsto (s:={p n}ᶜ))).mul (f.mul (c.continuousWithinAt.tendsto (s:={p n}ᶜ)))
    have q:4*Z n (p n)*(res n*Complex.Gamma (p k/2-p n/2))=weight k n:=by simp [Z,weight,h]
    apply (q ▸ g).congr';apply Eventually.of_forall;intro s
    change 4*Z n s*((Z n s*Complex.Gamma (Z n s-n))*Complex.Gamma (p k/2-s/2))=(s-p n)^2*Complex.Gamma (1-s/2)*Complex.Gamma (p k/2-s/2)
    rw [e₀,e₁];ring
theorem supported (k n:ℕ):weight k n≠0 ↔ k≤n:=by
  by_cases h:k≤n <;>simp [weight,h,Nat.factorial_ne_zero]
theorem pow_value (U:ℝ)(h:0<U)(n:ℕ):powU U (p n)=(U:ℂ)^(n+1):=by
  induction n with
  | zero=>simpa [p] using pval h
  | succ n ih=>
    have e:p (n+1)=p n+2:=by unfold p;push_cast;ring
    rw [e,show powU U (p n+2)=powU U (p n)*powU U 2 by unfold powU;rw [←Complex.exp_add];congr 1;ring,ih,pval h,pow_succ (U:ℂ) (n+1)]
theorem log_coeff (k n:ℕ)(U:ℝ)(hU:0<U)(M:ℂ→ℂ)(c:ContinuousAt M (p n)):
    Tendsto (fun s:ℂ=>(s-p n)*(powU U s-(U:ℂ)^(n+1))*
      Complex.Gamma (1-s/2)*Complex.Gamma (p k/2-s/2)*M s)
      (𝓝[≠] (p n)) (𝓝 (weight k n*((U:ℂ)^(n+1)*(log U:ℂ)/2)*M (p n))):=by
  have dr:HasDerivAt (powU U) ((U:ℂ)^(n+1)*(log U:ℂ)/2) (p n):=by
    have h:=(((hasDerivAt_id (p n)).div_const 2).mul_const (log U:ℂ)).cexp
    convert! h using 1;change _=powU U (p n)*(1/2*(log U:ℂ));rw [pow_value U hU];ring
  have z:=hasDerivAt_iff_tendsto_slope.mp dr
  simp only [slope_fun_def_field,pow_value U hU] at z
  have H:=((both k n).mul z).mul (c.continuousWithinAt.tendsto (s:={p n}ᶜ))
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with s hs
  change ((s-p n)^2*Complex.Gamma (1-s/2)*Complex.Gamma (p k/2-s/2))*
    ((powU U s-(U:ℂ)^(n+1))/(s-p n))*M s=_
  field_simp [sub_ne_zero.mpr hs] <;>ring
#print axioms both
#print axioms log_coeff
end
end AdS4CFT3.MellinEvenKKPole
