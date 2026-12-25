import AdS4CFT3.MellinKKBothBulkOptical
/-! # Exchange-tower Gauss sum, derived without using a mixed OPE table

When the crossed graviton tower is expanded in angular Barnes modes its
KK descendant sum is ₂F₁(1/2,1/2;c;1) at integer c. An explicit
telescoper reduces it to the Wallis boundary term; all higher c follow.
The sum is positive termwise, permitting the subsequent Tonelli swap. -/
namespace AdS4CFT3.MellinOddGravityGauss
open Real Filter Finset MellinEvenKKR4Sum MellinTwistFourOPE
open scoped Topology
noncomputable section
/-- a_t(n)=(1/2)_n²/[n! (n+t)!], with c=t+1. -/
def a (t n:ℕ):ℚ:=hf n^2/(f n*f (n+t))
theorem nonneg (t n:ℕ):0≤(a t n:ℝ):=by
  have h:0<a t n:=by unfold a;have :=hp n;have :=fp n;have :=fp (n+t);positivity
  exact_mod_cast h.le
theorem diff (t n:ℕ):((n:ℚ)+1)*a t (n+1)-n*a t n=
    ((t:ℚ)+1/2)^2*a (t+1) n-t*a t n:=by
  unfold a;rw [MellinDescendantWeights.hf_succ,MellinKKPhaseGrowth.fs n,show n+1+t=(n+t)+1 by omega,
    show n+(t+1)=(n+t)+1 by omega,MellinKKPhaseGrowth.fs (n+t)];push_cast
  field_simp [(fp _).ne',show (n:ℚ)+1≠0 by positivity,show (n:ℚ)+t+1≠0 by positivity] <;>ring
theorem telescopes (t N:ℕ):((t:ℚ)+1/2)^2*(∑n∈range N,a (t+1) n)=
    N*a t N+t*(∑n∈range N,a t n):=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ,sum_range_succ,mul_add,ih];push_cast
    linear_combination -(diff t N)
theorem a0 (n:ℕ):Wallis.W n*(a 0 n:ℝ)*(2*n+1)=1:=by
  have h:=MellinKKPhaseGrowth.W n
  have v (n:ℕ):(MellinEvenKKConvolution.H n:ℝ)=((n:ℝ)+1/2)*(hf n:ℝ)/(f n:ℝ):=by
    unfold MellinEvenKKConvolution.H;rw [MellinDescendantWeights.hf_succ];push_cast;rfl
  rw [v] at h;unfold a;rw [Nat.add_zero];push_cast
  have nz:2*(n:ℝ)+1≠0:=by positivity
  have h':(f n:ℝ)≠0:=by exact_mod_cast (fp n).ne'
  field_simp [h'] at h ⊢
  nlinarith only [h]
theorem wall:Tendsto (fun n:ℕ=>(n:ℝ)*(a 0 n:ℝ)) atTop (𝓝 (1/π)):=by
  have e (n:ℕ):(n:ℝ)*(a 0 n:ℝ)=MellinOddKKRadial.r 0 (1/2) n/(2*Wallis.W n):=by
    unfold MellinOddKKRadial.r
    field_simp [(Wallis.W_pos n).ne',show (n:ℝ)+1/2≠0 by positivity]
    linear_combination (n:ℝ)*a0 n
  simp only [e];have h:=(MellinOddKKRadial.linear_ratio 0 (1/2) (by norm_num)).div
    ((tendsto_const_nhds (x:=(2:ℝ))).mul Wallis.tendsto_W_nhds_pi_div_two) (by positivity:2*(π/2)≠0)
  change Tendsto _ _ (𝓝 (1/(2*(π/2)))) at h
  rw [show 2*(π/2)=π by ring] at h;exact h
theorem boundary (t:ℕ):Tendsto (fun n:ℕ=>(n:ℝ)*(a (t+1) n:ℝ)) atTop (𝓝 0):=by
  have e (k n:ℕ):(a (k+1) n:ℝ)=(a k n:ℝ)/((n:ℝ)+k+1):=by
    unfold a;rw [show n+(k+1)=(n+k)+1 by omega,MellinKKPhaseGrowth.fs];push_cast;simp only [div_eq_mul_inv,mul_inv_rev];ring
  induction t with
  | zero=>
    have d:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    simpa only [e,Nat.cast_zero,add_zero,mul_div_assoc] using wall.div_atTop d
  | succ t ih=>
    have d:Tendsto (fun n:ℕ=>(n:ℝ)+(t+1:ℕ)+1) atTop atTop:=
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=((t+1:ℕ):ℝ)))).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    have g (n:ℕ):(n:ℝ)*(a (t+1+1) n:ℝ)=((n:ℝ)*(a (t+1) n:ℝ))/((n:ℝ)+(t+1:ℕ)+1):=by rw [e (t+1) n];ring
    simp only [g];exact ih.div_atTop d
def S (t:ℕ):ℝ:=Gamma (t+1)/Gamma ((t:ℝ)+3/2)^2
theorem growS (t:ℕ):S (t+1)=((t:ℝ)+1)*S t/((t:ℝ)+3/2)^2:=by
  unfold S;push_cast
  rw [show (t:ℝ)+1+3/2=(t+3/2)+1 by ring,Gamma_add_one (by positivity:(t:ℝ)+3/2≠0),
    Gamma_add_one (by positivity:(t:ℝ)+1≠0)];simp only [div_eq_mul_inv,mul_pow,mul_inv_rev,inv_pow];ring
theorem gauss (t:ℕ):HasSum (fun n=>(a (t+1) n:ℝ)) (S t):=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>nonneg (t+1) n) (S t)).2
  have f (u n:ℕ):∑j∈range n,(a (u+1) j:ℝ)=((n:ℝ)*(a u n:ℝ)+u*∑j∈range n,(a u j:ℝ))/((u:ℝ)+1/2)^2:=by
    have x:=congrArg (fun y:ℚ=>(y:ℝ)) (telescopes u n);push_cast at x
    apply (eq_div_iff (by positivity:((u:ℝ)+1/2)^2≠0)).2;linear_combination x
  induction t with
  | zero=>
    have b:S 0=4/π:=by
      unfold S;norm_num only [Nat.cast_zero,zero_add,Gamma_one]
      rw [show (3/2:ℝ)=1/2+1 by ring,Gamma_add_one (by norm_num),Gamma_one_half_eq,mul_pow,sq_sqrt pi_nonneg];ring
    rw [b];simp only [f 0,Nat.cast_zero,zero_mul,add_zero,zero_add]
    have g:=wall.div_const ((1/2:ℝ)^2)
    convert g using 2 <;>ring
  | succ t ih=>
    simp only [f (t+1)]
    have g:=((boundary t).add ((tendsto_const_nhds (x:=((t+1:ℕ):ℝ))).mul ih)).div_const ((((t+1:ℕ):ℝ)+1/2)^2)
    rw [growS];convert g using 2 <;>push_cast <;>ring
#print axioms gauss
end
end AdS4CFT3.MellinOddGravityGauss
