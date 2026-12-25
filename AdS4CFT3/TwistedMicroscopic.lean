import AdS4CFT3.TwistedPairContinuum
/-! # Matrix-pair expression in the original finite eigenvalue coordinates
The neighbors in the previous proof are exactly the N(N−1)/2 strict pairs.
For every N the mode sum can be put *inside* each pair; at each nonzero
separation it is absolutely convergent. The normalization is 1/(N√N). -/
noncomputable section
namespace AdS4CFT3.Twisted
open Filter Finset Set MeasureTheory
open scoped Topology
def gap (X:ℝ→ℝ)(N i j:ℕ):ℝ:=Real.sqrt N*(X (origin N j)-X (origin N i))
def microMode (p:ℕ)(X:ℝ→ℝ)(A:ℕ→ℝ→ℝ→ℝ)(N i j n:ℕ):ℝ:=
  A n (origin N i) (origin N j)/(n:ℝ)^p*Real.exp (-(n:ℝ)*gap X N i j)
def microPairs (p:ℕ)(X:ℝ→ℝ)(A:ℕ→ℝ→ℝ→ℝ)(N:ℕ):ℝ:=
  (1/((N:ℝ)*Real.sqrt N))*∑i∈range N,∑l∈range (neighbours N i),∑'n:ℕ,microMode p X A N i (i+l+1) n
theorem neighbour_coordinate {N:ℕ}(hN:0<N)(i l:ℕ):
    origin N i+scaleN N*sample (scaleN N) l=origin N (i+l+1):=by
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  unfold origin sample scaleN;rw [←mul_assoc,←mul_inv,←sq,Real.sq_sqrt hn.le];push_cast;ring
theorem discrete_separation {N:ℕ}(hN:0<N)(X:ℝ→ℝ)(i l:ℕ):
    separation X (origin N i) (scaleN N) (scaleN N) l=gap X N i (i+l+1):=by
  unfold separation gap;rw [neighbour_coordinate hN,scaleN,div_inv_eq_mul];ring
private theorem exp_summable {p:ℕ}(hp:0<p){a:ℕ→ℝ}{M b:ℝ}(hM:0≤M)(ha:∀n,|a n|≤M)(hb:0<b):
    Summable (fun n:ℕ=>a n/(n:ℝ)^p*Real.exp (-(n:ℝ)*b)):=by
  have he:Real.exp (-b)<1:=by rw [Real.exp_lt_one_iff];linarith
  apply ((summable_geometric_of_lt_one (Real.exp_pos _).le he).mul_left M).of_norm_bounded
  intro n;rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (show 0≤(n:ℝ)^p by positivity),←Real.exp_nat_mul,show (n:ℝ)*(-b)= -(n:ℝ)*b by ring]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  by_cases hn:n=0
  · simp [hn,zero_pow hp.ne',hM]
  · have hn':1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hn')).trans (ha n)
theorem micro_summable {X d:ℝ→ℝ}{c K M:ℝ}{A:ℕ→ℝ→ℝ→ℝ}
    (H:Cloud X d c K)(F:PairFields A M){N i l:ℕ}(hi:i<N)(hl:l<neighbours N i){p:ℕ}(hp:0<p):
    Summable (microMode p X A N i (i+l+1)):=by
  have hN:=Nat.zero_lt_of_lt hi;have h:0<scaleN N:=by unfold scaleN;positivity
  have hu:scaleN N*scaleN N*(neighbours N i:ℝ)≤1-origin N i:=by
    rw [scaled_width hN hi];exact sub_le_self _ (by positivity)
  have hq:=origin_valid hi
  have hg:0<gap X N i (i+l+1):=by
    rw [←discrete_separation hN]
    apply lt_of_lt_of_le _ (lowPlace h h hl hu (H.regular _ hq)).1
    apply mul_pos H.pos;unfold sample;positivity
  apply exp_summable hp F.nonneg _ hg
  intro n;rw [←neighbour_coordinate hN i l];exact F.bounded _ _ _ hq (displ h h hl hu)
theorem micro_eq_empirical {X d:ℝ→ℝ}{c K M:ℝ}{A:ℕ→ℝ→ℝ→ℝ}
    (H:Cloud X d c K)(F:PairFields A M){N:ℕ}(hN:0<N){p:ℕ}(hp:0<p):
    microPairs p X A N=empiricalPairs p X A N:=by
  classical
  have per (i n:ℕ):qpMode X A N i n/(n:ℝ)^p=
      scaleN N*∑l∈range (neighbours N i),microMode p X A N i (i+l+1) n:=by
    unfold qpMode quantileMode movingMode sampled microMode
    simp_rw [neighbour_coordinate hN,discrete_separation hN]
    rw [mul_div_assoc,Finset.sum_div];congr 1;apply Finset.sum_congr rfl;intro l hl;ring
  have row (i:ℕ)(hi:i<N):qpRow p X A N i=
       scaleN N*∑l∈range (neighbours N i),∑'n:ℕ,microMode p X A N i (i+l+1) n:=by
    unfold qpRow;simp_rw [per];rw [tsum_mul_left,Summable.tsum_finsetSum]
    intro l hl;exact micro_summable H F hi (mem_range.mp hl) hp
  unfold microPairs empiricalPairs
  rw [show 1/((N:ℝ)*Real.sqrt N)=1/(N:ℝ)*scaleN N by unfold scaleN;ring,mul_assoc,Finset.mul_sum]
  congr 1;apply Finset.sum_congr rfl;intro i hi;exact (row i (mem_range.mp hi)).symm
theorem microscopic_pair_limit {X d:ℝ→ℝ}{c K M:ℝ}{A:ℕ→ℝ→ℝ→ℝ}
    (H:Cloud X d c K)(F:PairFields A M){p:ℕ}(hp:0<p):
    Tendsto (microPairs p X A) atTop (𝓝 (∫t:ℝ in Set.Ico 0 1,(1/d t)*(∑'n:ℕ,A n t t/(n:ℝ)^(p+1)))):=by
  apply (finite_pair_limit H F hp).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact (micro_eq_empirical H F hN hp).symm
#print axioms microscopic_pair_limit
end AdS4CFT3.Twisted

