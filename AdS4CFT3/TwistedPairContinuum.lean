import AdS4CFT3.TwistedRows
import Mathlib.MeasureTheory.Function.Floor
/-! # Global finite-pair limit, integrated over all empirical quantiles
The outer sum is not replaced by an integral as an assumption: it is the
exact cell integral of the finite observable, with endpoint control,
pointwise row limits and an integrable uniform bound. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Finset Filter Set MeasureTheory
open scoped Topology
private theorem envelope {p:ℕ}(hp:0<p)(M c:ℝ):Summable (fun n:ℕ=>(M/c)/(n:ℝ)^(p+1)):=by
  simpa only [div_eq_mul_inv,one_mul] using
    (Real.summable_one_div_nat_pow.mpr (show 1<p+1 by omega)).mul_left (M/c)
private theorem row_majorant {X d:ℝ→ℝ}{c K M:ℝ}{A:ℕ→ℝ→ℝ→ℝ}
    (H:Cloud X d c K)(F:PairFields A M){N i:ℕ}(hi:i<N){p:ℕ}(hp:0<p)(n:ℕ):
    ‖qpMode X A N i n/(n:ℝ)^p‖≤(M/c)/(n:ℝ)^(p+1):=by
  by_cases hn:n=0
  · simp [hn,zero_pow hp.ne']
  · have hn':0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (pow_nonneg hn'.le _)]
    calc
      _≤(M/((n:ℝ)*c))/(n:ℝ)^p:=div_le_div_of_nonneg_right (mode_major H F hi (Nat.pos_of_ne_zero hn)) (pow_nonneg hn'.le _)
      _= _:=by rw [pow_succ];ring
theorem pointwise_row {X d:ℝ→ℝ}{c K M:ℝ}{A:ℕ→ℝ→ℝ→ℝ}
    (H:Cloud X d c K)(F:PairFields A M){t:ℝ}(ht:t∈Set.Ico 0 1){p:ℕ}(hp:0<p):
    Tendsto (fun N=>qpRow p X A N (bin N t)) atTop
      (𝓝 ((1/d t)*(∑'n:ℕ,A n t t/(n:ℝ)^(p+1)))):=by
  unfold qpRow;rw [←tsum_mul_left]
  apply tendsto_tsum_of_dominated_convergence (envelope hp M c)
  · intro n;by_cases hn:n=0
    · simp [hn,zero_pow hp.ne']
    · have hh:=(quantile_row_mode H F ht (Nat.pos_of_ne_zero hn)).div_const ((n:ℝ)^p)
      convert hh using 1;rw [pow_succ];ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact row_majorant H F (bin_bounds hN ht).1 hp
def empiricalPairs (p:ℕ)(X:ℝ→ℝ)(A:ℕ→ℝ→ℝ→ℝ)(N:ℕ):ℝ:=1/(N:ℝ)*∑i∈range N,qpRow p X A N i
theorem finite_pair_limit {X d:ℝ→ℝ}{c K M:ℝ}{A:ℕ→ℝ→ℝ→ℝ}
    (H:Cloud X d c K)(F:PairFields A M){p:ℕ}(hp:0<p):
    Tendsto (empiricalPairs p X A) atTop (𝓝 (∫t:ℝ in Set.Ico 0 1,(1/d t)*(∑'n:ℕ,A n t t/(n:ℝ)^(p+1)))):=by
  let bound:ℝ:=∑'n:ℕ,(M/c)/(n:ℝ)^(p+1)
  have Hmeas (N:ℕ):Measurable (fun t:ℝ=>qpRow p X A N (bin N t)):=by
    have hb:Measurable (bin N):=Nat.measurable_floor.comp (measurable_const.mul measurable_id)
    exact (measurable_from_nat (f:=qpRow p X A N)).comp hb
  have hm:Tendsto (fun N=>∫t:ℝ in Set.Ico 0 1,qpRow p X A N (bin N t)) atTop (𝓝 (∫t:ℝ in Set.Ico 0 1,(1/d t)*(∑'n:ℕ,A n t t/(n:ℝ)^(p+1)))):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun _=>bound)
      (.of_forall fun N=>(Hmeas N).aestronglyMeasurable) ?_ (integrableOn_const (by finiteness)) ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ico] with t ht
      exact tsum_of_norm_bounded (envelope hp M c).hasSum (row_majorant H F (bin_bounds hN ht).1 hp)
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ico] with t ht
      exact pointwise_row H F ht hp
  apply hm.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact exact_cell_quadrature hN _
def fermionPhase (S:ℝ→ℝ)(u v:ℝ→ℝ)(Δ:ℝ)(n:ℕ)(t q:ℝ):ℝ:=
    S ((n:ℝ)*(v q-u t+Δ))
theorem phase_fields {S u v:ℝ→ℝ}{Δ L:ℝ}(hS:Continuous S)(hsb:∀x,|S x|≤1)
    (hs:∀x y,|S x-S y|≤|x-y|)(hL:0≤L)(hu:ContinuousOn u (Set.Icc 0 1))(hv:ContinuousOn v (Set.Icc 0 1))
    (lip:∀q r,q∈Set.Icc 0 1 → r ∈ Set.Icc 0 (1-q)→|v (q+r)-v q|≤L*r):
    PairFields (fermionPhase S u v Δ) 1:=by
  refine ⟨by norm_num,fun n q r _ _=>hsb _,?_,?_⟩
  · intro n;refine ⟨n*L,by positivity,?_⟩;intro q r hq hr
    unfold fermionPhase
    calc
      _≤|(n:ℝ)*(v (q+r)-u q+Δ)-n*(v q-u q+Δ)|:=hs _ _
      _=(n:ℝ)*|v (q+r)-v q|:=by rw [show (n:ℝ)*(v (q+r)-u q+Δ)-n*(v q-u q+Δ)=
          n*(v (q+r)-v q) by ring,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
      _≤ _:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (lip _ _ hq hr) (Nat.cast_nonneg _)
  · intro n;unfold fermionPhase
    exact hS.comp_continuousOn (continuousOn_const.mul ((hv.sub hu).add continuousOn_const))
/-- The cubic Bethe kernel or the logarithmic index kernel follows from
the same finite cloud (the two actual bounded sine/cosine phases). -/
theorem finite_bethe_bernoulli {X d u v:ℝ→ℝ}{c K L Δ:ℝ}(H:Cloud X d c K)
    (hL:0≤L)(hu:ContinuousOn u (Set.Icc 0 1))(hv:ContinuousOn v (Set.Icc 0 1))
    (lip:∀q r,q∈Set.Icc 0 1 → r ∈ Set.Icc 0 (1-q)→|v (q+r)-v q|≤L*r)
    (branch:∀t∈Set.Ico 0 1,0≤v t-u t+Δ ∧ v t-u t+Δ≤2*Real.pi):
    Tendsto (fun N=>2*empiricalPairs 2 X (fermionPhase Real.sin u v Δ) N) atTop
      (𝓝 (∫t:ℝ in Set.Ico 0 1,g 1 Real.pi (v t-u t+Δ)/d t)) ∧
    Tendsto (fun N=>2*empiricalPairs 1 X (fermionPhase Real.cos u v Δ) N) atTop
      (𝓝 (∫t:ℝ in Set.Ico 0 1,gp 1 Real.pi (v t-u t+Δ)/d t)):=by
  constructor
  · have hh:=(finite_pair_limit H (phase_fields (Δ:=Δ) Real.continuous_sin Real.abs_sin_le_one
        Real.abs_sin_sub_sin_le hL hu hv lip) (by norm_num:0<2)).const_mul 2
    convert hh using 1
    apply congrArg nhds;rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ico;intro t ht
    dsimp only;unfold fermionPhase;rw [(tri_fourier (branch t ht).1 (branch t ht).2).tsum_eq];ring
  · have hh:=(finite_pair_limit H (phase_fields (Δ:=Δ) Real.continuous_cos Real.abs_cos_le_one
        Real.abs_cos_sub_cos_le hL hu hv lip) (by norm_num:0<1)).const_mul 2
    convert hh using 1
    apply congrArg nhds;rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ico;intro t ht
    dsimp only;unfold fermionPhase;rw [(di_fourier (branch t ht).1 (branch t ht).2).tsum_eq];ring
#print axioms finite_pair_limit
#print axioms finite_bethe_bernoulli
end AdS4CFT3.Twisted

