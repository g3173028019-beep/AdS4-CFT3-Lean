import AdS4CFT3.TwistedUniformBulk
/-! # Fraction of finite Bethe equations with an appreciable residual
The equations live on a regular trial and ε is arbitrary and fixed.
An exact reflection pairs the two discarded edge intervals, while the
interior maximum tends to zero. This establishes convergence in empirical
density without assuming pointwise or uniform behavior at the actual endpoints. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Finset
open scoped Topology
def badRows (s:Bool)(N:ℕ)(ε:ℝ):Finset ℕ:= (range N).filter fun i=>ε≤‖openProduct s N i-1‖
def lowRows (N:ℕ)(δ:ℝ):Finset ℕ:=(range N).filter fun i=>openQuantile N i<δ
def highRows (N:ℕ)(δ:ℝ):Finset ℕ:=(range N).filter fun i=>1-δ<openQuantile N i
theorem open_reflection {N i:ℕ}(hi:i<N):openQuantile N (N-1-i)=1-openQuantile N i:=by
  unfold openQuantile origin
  rw [Nat.cast_add_one,Nat.cast_add_one,Nat.cast_add_one,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  field_simp;ring
theorem edge_bound (N:ℕ)(δ:ℝ):(lowRows N δ).card+(highRows N δ).card≤2*⌈δ*((N:ℝ)+1)⌉₊:=by
  have H:(lowRows N δ)⊆range ⌈δ*((N:ℝ)+1)⌉₊:=by
    intro i hi;obtain ⟨hi,H⟩:=mem_filter.mp hi
    rw [mem_range,Nat.lt_ceil];unfold openQuantile origin at H
    push_cast at H
    have e:=(div_lt_iff₀ (by positivity:0<(N:ℝ)+1)).mp H;linarith
  have l:=(Finset.card_le_card H);rw [card_range] at l
  have u:(highRows N δ).card≤(lowRows N δ).card:=by
    apply Finset.card_le_card_of_injOn (fun i=>N-1-i)
    · intro i hi;obtain ⟨hi,hq⟩:=mem_filter.mp hi;have hi':=mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by change N-1-i<N;omega),by rw [open_reflection hi'];linarith⟩
    · intro i hi j hj e;have hi':=mem_range.mp (mem_filter.mp hi).1
      have hj':=mem_range.mp (mem_filter.mp hj).1;change N-1-i=N-1-j at e;omega
  omega
theorem density_bound (s:Bool){ε δ:ℝ}(he:0<ε)(hd:0<δ):
    ∀ᶠ N in atTop,(badRows s N ε).card≤2*⌈δ*((N:ℝ)+1)⌉₊:=by
  filter_upwards [compact_uniform hd (show 1-δ<1 by linarith) he s] with N h
  have B:badRows s N ε⊆lowRows N δ∪highRows N δ:=by
    intro i hi;obtain ⟨hi,E⟩:=mem_filter.mp hi
    have ii:=mem_range.mp hi
    by_cases hc:openQuantile N i<δ
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,hc⟩))
    · have H:1-δ<openQuantile N i:=by by_contra! h';exact (not_lt_of_ge E) (h i ii ⟨le_of_not_gt hc,h'⟩)
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,H⟩))
  exact (card_le_card B).trans ((card_union_le _ _).trans (edge_bound N δ))
theorem bad_fraction {ε:ℝ}(he:0<ε)(s:Bool):
    Tendsto (fun N=>(↑(badRows s N ε).card:ℝ)/N) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds];intro η hη
  let δ:=η/4
  have hd:0<δ:=by dsimp [δ];positivity
  have hu:2*δ<η:=by dsimp [δ];linarith
  have H0:Tendsto (fun N:ℕ=>2*δ+2*(δ+1)/(N:ℝ)) atTop (𝓝 (2*δ)):=by
    simpa using (tendsto_const_nhds (x:=2*δ)).add ((tendsto_const_nhds (x:=2*(δ+1))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [density_bound s he hd,H0.eventually (Iio_mem_nhds hu),eventually_gt_atTop (0:ℕ)] with N b hu' hN
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  have hb:((badRows s N ε).card:ℝ)≤2*⌈δ*((N:ℝ)+1)⌉₊:=by exact_mod_cast b
  have bound:((badRows s N ε).card:ℝ)≤2*(δ*((N:ℝ)+1)+1):=by
    have c:=Nat.ceil_lt_add_one (show 0≤δ*((N:ℝ)+1) by positivity);linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  calc
    _≤2*(δ*((N:ℝ)+1)+1)/N:=div_le_div_of_nonneg_right bound hn.le
    _=2*δ+2*(δ+1)/N:=by field_simp;ring
    _<η:=hu'
#print axioms bad_fraction
end AdS4CFT3.Twisted.RadialBethe
