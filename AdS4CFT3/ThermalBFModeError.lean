import AdS4CFT3.ThermalBFModeSum
import AdS4CFT3.ThermalBFTimeResponse

/-! Absolute, quantitatively controlled completeness of the BF damped poles.
Once the local harmonic counterterm has been paired, truncation at N≥1 has
a uniform explicit 1/N error; the bound does not lose an inverse power of
the distance to the first line of poles. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter
open scoped Topology BigOperators
noncomputable section

lemma bfTerm_bound {b:ℂ}(B:0<b.re){n:ℕ}(N:0<n):
    ‖bfPoleTerm b n‖≤‖1-b‖*(1/(n:ℝ)-1/((n:ℝ)+1)):=by
  have T:0<(n:ℝ):=by exact_mod_cast N
  have A:(n:ℝ)<‖(n:ℂ)+b‖:=lt_of_lt_of_le (by rw[Complex.add_re,Complex.natCast_re];linarith) (Complex.re_le_norm _)
  have F:(n:ℂ)+b≠0:=norm_pos_iff.mp (T.trans A)
  have R:‖(n:ℂ)+1‖=(n:ℝ)+1:=by rw[←Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
  have E:bfPoleTerm b n=(1-b)/(((n:ℂ)+b)*((n:ℂ)+1)):=by unfold bfPoleTerm;field_simp [F,n.cast_add_one_ne_zero] <;> ring
  rw[E,norm_div,norm_mul,R,show 1/(n:ℝ)-1/((n:ℝ)+1)=1/((n:ℝ)*((n:ℝ)+1)) by field_simp [T.ne',show 0<(n:ℝ)+1 by positivity] <;> ring,←div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (mul_le_mul_of_nonneg_right A.le (by positivity))
lemma bf_tail_norm_sharp {b:ℂ}(B:0<b.re){N:ℕ}(P:0<N)(M:ℕ):
    ∑j∈Finset.range M,‖bfPoleTerm b (N+j)‖≤‖1-b‖*(1/(N:ℝ)-1/((N:ℝ)+M)):=by
  induction M with
  | zero=>simp
  | succ m H=>
    rw[Finset.sum_range_succ]
    have W:=bfTerm_bound B (n:=N+m) (by omega)
    calc _≤_:=add_le_add H W
         _=_:=by push_cast;ring
lemma bf_tail_norm {b:ℂ}(B:0<b.re){N:ℕ}(P:0<N)(M:ℕ):
    ∑j∈Finset.range M,‖bfPoleTerm b (N+j)‖≤‖1-b‖/(N:ℝ):=by
  apply (bf_tail_norm_sharp B P M).trans
  calc _≤‖1-b‖*(1/(N:ℝ)):=mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (norm_nonneg _)
       _=_:=by ring
theorem bf_terms_summable {b:ℂ}(B:0<b.re):Summable (fun n:ℕ=>‖bfPoleTerm b n‖):=by
  apply (summable_nat_add_iff 1).mp;apply summable_of_sum_range_le (c:=‖1-b‖) (fun _=>norm_nonneg _);intro M
  simpa only[Nat.cast_one,div_one,Nat.add_comm 1] using bf_tail_norm B (N:=1) (by decide) M
theorem bf_digamma_error {b:ℂ}(B:0<b.re){N:ℕ}(P:0<N):
    ‖(Complex.digamma 1-Complex.digamma b)-(∑j∈Finset.range N,bfPoleTerm b j)‖≤‖1-b‖/(N:ℝ):=by
  let S:=fun m:ℕ=>∑j∈Finset.range m,bfPoleTerm b j
  have T:Tendsto (fun m:ℕ=>S (N+m)) atTop (𝓝 (Complex.digamma 1-Complex.digamma b)):=by simpa only[Function.comp_def,Nat.add_comm N] using (bf_partial_fraction_limit B).comp (tendsto_add_atTop_nat N)
  apply le_of_tendsto' ((T.sub_const (S N)).norm);intro m;unfold S;rw[Finset.sum_range_add,add_sub_cancel_left]
  exact (norm_sum_le _ _).trans (bf_tail_norm B P m)

def bfFrequencyTerm (k:ℝ)(w:ℂ)(n:ℕ):ℂ:=((2*(n:ℂ)+1)-I*(w-(k:ℂ)))⁻¹+((2*(n:ℂ)+1)-I*(w+(k:ℂ)))⁻¹-((n:ℂ)+1)⁻¹
lemma bfFrequencyTerm_eq (k:ℝ)(w:ℂ)(n:ℕ):
    bfFrequencyTerm k w n=(bfPoleTerm (aMode 0 k w) n+bfPoleTerm (bMode 0 k w) n)/2:=by
  have A:2*((n:ℂ)+aMode 0 k w)=(2*(n:ℂ)+1)-I*(w-(k:ℂ)):=by unfold aMode gaussA horizonExp betaMinus;push_cast;ring
  have B:2*((n:ℂ)+bMode 0 k w)=(2*(n:ℂ)+1)-I*(w+(k:ℂ)):=by unfold bMode gaussB horizonExp betaMinus;push_cast;ring
  rw[bfFrequencyTerm,←A,←B,bfPoleTerm,bfPoleTerm,mul_inv,mul_inv];ring
theorem bf_quasinormal_completeness (k μ:ℝ){w:ℂ}(W: -1<w.im):
    HasSum (bfFrequencyTerm k w) (bfResponse k w) ∧
    ∀N:ℕ,0<N→‖bfScheme k w μ-((Real.log μ:ℂ)+∑j∈Finset.range N,bfFrequencyTerm k w j)‖≤
      (‖1-aMode 0 k w‖+‖1-bMode 0 k w‖)/(2*N):=by
  let a:=aMode 0 k w;let b:=bMode 0 k w
  have U:=upper_real_parts 0 k w
  have A:0<a.re:=by unfold a;rw[U.1];linarith
  have B:0<b.re:=by unfold b;rw[U.2];linarith
  have H:HasSum (bfPoleTerm a) (Complex.digamma 1-Complex.digamma a):=(hasSum_iff_tendsto_nat_of_summable_norm (bf_terms_summable A)).mpr (bf_partial_fraction_limit A)
  have J:HasSum (bfPoleTerm b) (Complex.digamma 1-Complex.digamma b):=(hasSum_iff_tendsto_nat_of_summable_norm (bf_terms_summable B)).mpr (bf_partial_fraction_limit B)
  constructor
  · have D:((Complex.digamma 1-Complex.digamma a)+(Complex.digamma 1-Complex.digamma b))/2=bfResponse k w:=by unfold bfResponse bfDatum a b;ring
    rw[←D];apply ((H.add J).div_const (2:ℂ)).congr_fun;intro n;exact bfFrequencyTerm_eq k w n
  · intro N P
    let e:=fun z:ℂ=>(Complex.digamma 1-Complex.digamma z)-(∑j∈Finset.range N,bfPoleTerm z j)
    have E:bfScheme k w μ-((Real.log μ:ℂ)+∑j∈Finset.range N,bfFrequencyTerm k w j)=(e a+e b)/2:=by
      simp_rw[bfFrequencyTerm_eq];rw[←Finset.sum_div,Finset.sum_add_distrib];unfold e a b bfScheme bfResponse bfDatum;ring
    rw[E,norm_div,Complex.norm_ofNat];change ‖e a+e b‖/2≤(‖1-a‖+‖1-b‖)/(2*(N:ℝ))
    calc _≤(‖e a‖+‖e b‖)/2:=by gcongr;exact norm_add_le _ _
         _≤(‖1-a‖/(N:ℝ)+‖1-b‖/(N:ℝ))/2:=by gcongr <;> exact bf_digamma_error (by assumption) P
         _=_:=by ring
#print axioms bf_quasinormal_completeness
end
end AdS4CFT3.Scalar.Thermal
