import AdS4CFT3.ThermalBFModeError
import AdS4CFT3.ThermalBFQuasinormal

/-! The explicitly subtracted quasinormal expansion extends to the *whole*
frequency plane away from the two pole lattices. A compact-uniform explicit
tail bound is obtained after the truncation crosses the real-part barrier,
not by analytically continuing a numerical approximation. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology BigOperators
noncomputable section

lemma bfHalf_sum_right {b:ℂ}(B:0<b.re):
    HasSum (bfPoleTerm b) (Complex.digamma 1-Complex.digamma b):=
  (hasSum_iff_tendsto_nat_of_summable_norm (bf_terms_summable B)).mpr (bf_partial_fraction_limit B)
lemma bf_prefix_recurrence {b:ℂ}(H:∀n:ℕ,b≠ -(n:ℂ))(N:ℕ):
    (∑j∈Finset.range N,bfPoleTerm b j)+(Complex.digamma (1+(N:ℂ))-Complex.digamma (b+(N:ℂ)))=Complex.digamma 1-Complex.digamma b:=by
  have H₁:=Complex.digamma_apply_add_nat (s:=1) (right_nat_avoid (by norm_num)) N
  have H₂:=Complex.digamma_apply_add_nat H N
  unfold bfPoleTerm;rw[Finset.sum_sub_distrib,H₁,H₂];simp only[add_comm (b:ℂ) (_:ℕ),add_comm (1:ℂ) (_:ℕ)];ring
theorem bfHalf_sum_off {b:ℂ}(H:∀n:ℕ,b≠ -(n:ℂ)):
    HasSum (bfPoleTerm b) (Complex.digamma 1-Complex.digamma b):=by
  obtain ⟨N,Q⟩:=exists_nat_gt (-b.re)
  have B:0<(b+(N:ℂ)).re:=by rw[Complex.add_re,Complex.natCast_re];linarith
  have A:0<((1:ℂ)+(N:ℂ)).re:=by simp;positivity
  have T:HasSum (fun j=>bfPoleTerm b (j+N)) (Complex.digamma (1+(N:ℂ))-Complex.digamma (b+(N:ℂ))):=by
    have E:(Complex.digamma 1-Complex.digamma (b+(N:ℂ)))-(Complex.digamma 1-Complex.digamma (1+(N:ℂ)))=Complex.digamma (1+(N:ℂ))-Complex.digamma (b+(N:ℂ)):=by ring
    rw[←E];apply ((bfHalf_sum_right B).sub (bfHalf_sum_right A)).congr_fun;intro n;unfold bfPoleTerm;push_cast;ring
  rw[←bf_prefix_recurrence H N];exact T.sum_range_add
lemma bf_deep_bound {b:ℂ}{n:ℕ}(N:0<n)(X: -(n:ℝ)/2≤b.re):
    ‖bfPoleTerm b n‖≤2*‖1-b‖*(1/(n:ℝ)-1/((n:ℝ)+1)):=by
  have T:0<(n:ℝ):=by exact_mod_cast N
  have A:(n:ℝ)/2≤‖(n:ℂ)+b‖:=le_trans (by rw[Complex.add_re,Complex.natCast_re];linarith) (Complex.re_le_norm _)
  have F:(n:ℂ)+b≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by positivity) A)
  have E:bfPoleTerm b n=(1-b)/(((n:ℂ)+b)*((n:ℂ)+1)):=by unfold bfPoleTerm;field_simp [F,n.cast_add_one_ne_zero] <;> ring
  have R:‖(n:ℂ)+1‖=(n:ℝ)+1:=by rw[←Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
  rw[E,norm_div,norm_mul,R,show 1/(n:ℝ)-1/((n:ℝ)+1)=1/((n:ℝ)*((n:ℝ)+1)) by field_simp [T.ne',show 0<(n:ℝ)+1 by positivity] <;> ring]
  calc _≤‖1-b‖/(((n:ℝ)/2)*((n:ℝ)+1)):=div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (mul_le_mul_of_nonneg_right A (by positivity))
       _=_:=by field_simp [T.ne',show 0<(n:ℝ)+1 by positivity] <;> ring
lemma bf_deep_tail {b:ℂ}{N:ℕ}(P:0<N)(X: -(N:ℝ)/2≤b.re)(M:ℕ):
    ∑j∈Finset.range M,‖bfPoleTerm b (N+j)‖≤2*‖1-b‖*(1/(N:ℝ)-1/((N:ℝ)+M)):=by
  induction M with
  | zero=>simp
  | succ m H=>
    rw[Finset.sum_range_succ]
    have W:=bf_deep_bound (b:=b) (n:=N+m) (by omega) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m])
    calc _≤_:=add_le_add H W
         _=_:=by push_cast;ring
lemma bf_global_error {b:ℂ}(H:∀n:ℕ,b≠ -(n:ℂ)){N:ℕ}(P:0<N)(X: -(N:ℝ)/2≤b.re):
    ‖(Complex.digamma 1-Complex.digamma b)-∑j∈Finset.range N,bfPoleTerm b j‖≤2*‖1-b‖/(N:ℝ):=by
  let S:=fun m:ℕ=>∑j∈Finset.range m,bfPoleTerm b j
  have T:Tendsto (fun m:ℕ=>S (N+m)) atTop (𝓝 (Complex.digamma 1-Complex.digamma b)):=by simpa only[Function.comp_def,Nat.add_comm N] using (bfHalf_sum_off H).tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  apply le_of_tendsto' ((T.sub_const (S N)).norm);intro m;unfold S;rw[Finset.sum_range_add,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans (le_trans (bf_deep_tail P X m) _)
  calc _≤2*‖1-b‖*(1/(N:ℝ)):=mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
       _=_:=by ring

theorem saturated_mittag_leffler (k μ:ℝ){w:ℂ}(X:∀n:ℕ,w≠qnm n 0 k)(Y:∀n:ℕ,w≠qnm n 0 (-k)):
    HasSum (bfFrequencyTerm k w) (bfResponse k w) ∧
    ∀N:ℕ,0<N→ -(N:ℝ)≤1+w.im→
      ‖bfScheme k w μ-((Real.log μ:ℂ)+∑j∈Finset.range N,bfFrequencyTerm k w j)‖≤
      (‖1-aMode 0 k w‖+‖1-bMode 0 k w‖)/(N:ℝ):=by
  let a:=aMode 0 k w;let b:=bMode 0 k w
  have A:∀n:ℕ,a≠ -(n:ℂ):=fun n E=>X n ((arg_eq_negNat_iff n 0 k w).mp (by simpa only[Complex.ofReal_zero,add_zero] using E))
  have B:∀n:ℕ,b≠ -(n:ℂ):=fun n E=>Y n ((arg_eq_negNat_iff n 0 (-k) w).mp (by simpa only[b,Complex.ofReal_zero,add_zero,symmetric_b] using E))
  constructor
  · have E:((Complex.digamma 1-Complex.digamma a)+(Complex.digamma 1-Complex.digamma b))/2=bfResponse k w:=by unfold bfResponse bfDatum a b;ring
    rw[←E];apply (((bfHalf_sum_off A).add (bfHalf_sum_off B)).div_const (2:ℂ)).congr_fun;intro n;exact bfFrequencyTerm_eq k w n
  · intro N P F
    let e:=fun c:ℂ=>(Complex.digamma 1-Complex.digamma c)-(∑j∈Finset.range N,bfPoleTerm c j)
    have V:=upper_real_parts 0 k w
    have C: -(N:ℝ)/2≤a.re:=by unfold a;rw[V.1];linarith
    have D: -(N:ℝ)/2≤b.re:=by unfold b;rw[V.2];linarith
    have E:bfScheme k w μ-((Real.log μ:ℂ)+∑j∈Finset.range N,bfFrequencyTerm k w j)=(e a+e b)/2:=by
      simp_rw[bfFrequencyTerm_eq];rw[←Finset.sum_div,Finset.sum_add_distrib];unfold e a b bfScheme bfResponse bfDatum;ring
    rw[E,norm_div,Complex.norm_ofNat];change ‖e a+e b‖/2≤(‖1-a‖+‖1-b‖)/(N:ℝ)
    calc _≤(‖e a‖+‖e b‖)/2:=by gcongr;exact norm_add_le _ _
         _≤(2*‖1-a‖/(N:ℝ)+2*‖1-b‖/(N:ℝ))/2:=by gcongr <;> exact bf_global_error (by assumption) P (by assumption)
         _=_:=by ring
#print axioms saturated_mittag_leffler
end
end AdS4CFT3.Scalar.Thermal
