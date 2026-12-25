import AdS4CFT3.TwistedRadialHadamardCap
import AdS4CFT3.TwistedRadialCollisionRate
/-!
# The sum of local collision costs at large rank

A single exponentially tight pair need not invalidate the complete
rate: its logarithm enters only the rows incident to it. In particular
a subextensive set of O(sqrt N)-cost rows is admissible. This is a
determinant upper bound, not a claim of pointwise spectral regularity.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Real Matrix Finset Filter
open scoped Matrix Topology

theorem site_cap_regulator {n : ℕ} (hn : 0<n) (k : ℝ) {K u m : ℝ} (hK : 0<K)
    (hu : 0<u) (hm : 1≤m) :
    siteCap n k (K*m) u ≤ collisionConst k K u*((n:ℝ)+1)^4*m^2 := by
  have nr : 1≤(n:ℝ) := by exact_mod_cast hn
  have non := zero_le_one.trans hm
  have n2 : (n:ℝ)≤(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have comp : siteCap n k (K*m) u ≤ spectralCap n k (K*m) u := by
    unfold siteCap spectralCap
    apply add_le_add
    · nlinarith only [mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (mul_nonneg hK.le non)]
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right n2 (sq_nonneg _)) hu.le
  exact comp.trans (spectral_cap_by_regulator n k hK hu hm)

theorem site_product_envelope {n : ℕ} (hn : 0<n) (k : ℝ) {K u : ℝ} (hK : 0<K)
    (hu : 0<u) (m : Fin n→ℝ) (hm : ∀ i,1≤m i) :
    (∏ i,siteCap n k (K*m i) u) ≤
      (collisionConst k K u*((n:ℝ)+1)^4)^n*(∏ i,m i)^2 := by
  have pos (i : Fin n) : 0≤siteCap n k (K*m i) u := by
    have mi := zero_le_one.trans (hm i)
    unfold siteCap
    positivity
  have b := prod_le_prod₀ (s:=univ) (fun i _=>pos i)
    (fun i _=>site_cap_regulator hn k hK hu (hm i))
  simpa [Finset.prod_mul_distrib,Finset.prod_pow] using b

theorem local_upper_log {N : ℕ} (hn : 0<N) {f C : ℝ} (hf : 0<f) (hC : 0<C)
    (m : Fin N→ℝ) (hm : ∀ i,0<m i)
    (bound : f≤(C*((N:ℝ)+1)^4)^N*(∏ i,m i)^2) :
    Real.log f/sizeScale N ≤ Real.log C/Real.sqrt N +
      4*(Real.log ((N:ℝ)+1)/Real.sqrt N)+2*((∑ i,Real.log (m i))/sizeScale N) := by
  have nr : 0<(N:ℝ) := by exact_mod_cast hn
  have np : 0<(N:ℝ)+1 := by positivity
  have prod : 0<∏ i,m i := prod_pos (fun i _=>hm i)
  have logU := Real.log_le_log hf bound
  rw [Real.log_mul (pow_pos (mul_pos hC (pow_pos np _)) _).ne' (pow_pos prod _).ne',
    Real.log_pow,Real.log_mul hC.ne' (pow_pos np _).ne',Real.log_pow,Real.log_pow,
    Real.log_prod (fun i _=>(hm i).ne')] at logU
  apply (div_le_iff₀ (scale_pos hn)).mpr
  convert logU using 1 <;> dsimp [sizeScale] <;> field_simp <;> ring

theorem complete_aggregate_rate (f : ℕ→ℝ) (m : (N:ℕ)→Fin N→ℝ) (k : ℝ)
    {K u : ℝ} (hK : 0<K) (hu : 0<u) (low : noNegativeRate f)
    (fpos : ∀ᶠ N : ℕ in atTop,0<f N) (m1 : ∀ᶠ N : ℕ in atTop,∀ i,1≤m N i)
    (bound : ∀ᶠ N : ℕ in atTop,f N≤∏ i,siteCap N k (K*m N i) u)
    (avg : Tendsto (fun N => (∑ i,Real.log (m N i))/sizeScale N) atTop (𝓝 0)) :
    Tendsto (fun N => Real.log (f N)/sizeScale N) atTop (𝓝 0) := by
  let C := collisionConst k K u
  have cp : 0<C := collisionConst_pos k hK hu
  have lim : Tendsto (fun N : ℕ => Real.log C/Real.sqrt N +
      4*(Real.log ((N:ℝ)+1)/Real.sqrt N)+2*((∑ i,Real.log (m N i))/sizeScale N)) atTop (𝓝 0) := by
    simpa using ((const_root_decay (Real.log C)).add (log_succ_root_decay.const_mul 4)).add (avg.const_mul 2)
  have cap : ∀ᶠ N : ℕ in atTop,Real.log (f N)/sizeScale N ≤ Real.log C/Real.sqrt N +
      4*(Real.log ((N:ℝ)+1)/Real.sqrt N)+2*((∑ i,Real.log (m N i))/sizeScale N) := by
    filter_upwards [fpos,m1,bound,eventually_gt_atTop 0] with n pos m0 B n0
    exact local_upper_log n0 pos cp _ (fun i=>zero_lt_one.trans_le (m0 i))
      (B.trans (site_product_envelope n0 k hK hu (m n) m0))
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [low (ε/2) (half_pos ep),cap,lim.eventually_lt_const ep] with n lo up strict
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith only [lo,ep],up.trans_lt strict⟩

/-- An explicit split of the summed regulator into the ordinary rows
and an exceptional set. Outside rows get a common logarithmic price;
inside the true local price need not have a uniform pointwise limit. -/
theorem split_local_cost {N : ℕ} (bad : Finset (Fin N)) (m : Fin N→ℝ)
    {a b : ℝ} (a0 : 0≤a) (b0 : 0≤b) (good : ∀ i,i∉bad → Real.log (m i)≤a)
    (fault : ∀ i,i∈bad → Real.log (m i)≤b) :
    (∑ i,Real.log (m i)) ≤ (N:ℝ)*a+(bad.card:ℝ)*b := by
  have g := sum_le_sum (s:=univ\bad) (fun i hi=>good i (mem_sdiff.mp hi).2)
  have f := sum_le_sum (s:=bad) (fun i hi=>fault i hi)
  have cn : (((univ\bad).card:ℕ):ℝ)≤(N:ℝ) := by exact_mod_cast (by
    simpa using card_le_univ (univ\bad) : (univ\bad).card≤N)
  have e := Finset.sum_sdiff (f:=fun i=>Real.log (m i)) (subset_univ bad)
  rw [←e]
  have gu : (∑ i ∈ univ\bad,Real.log (m i)) ≤ N*a :=
    g.trans (by simpa using mul_le_mul_of_nonneg_right cn a0)
  exact add_le_add gu (by simpa using f)

#print axioms complete_aggregate_rate
#print axioms split_local_cost
end AdS4CFT3.Twisted.RadialPinning
