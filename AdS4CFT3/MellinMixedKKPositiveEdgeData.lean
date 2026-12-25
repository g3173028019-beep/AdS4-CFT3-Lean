import AdS4CFT3.MellinMixedKKOpticalMoments
/-!
# The physical inward jets are Hausdorff moments

Positive integral remainders give two-sided finite-charge error bars in
the inward coordinate itself, with no alternating polynomial tails.
The normalized Nth remainder converges to the Nth compact-support
moment. Uniqueness of a one-sided limit then identifies that moment with
the previously certified coefficient of the *actual* optical cut.
-/
namespace AdS4CFT3.MellinMixedKKPositiveEdgeData
open Real Filter Finset MeasureTheory Set
open scoped Topology Interval
open MellinMixedKKOpticalMoments
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKAllEdgeOrders (ratio)
noncomputable section

theorem kernel_bounds {x t:ℝ} (hx:0<x) (hu:x<1) (ht:t∈Icc (0:ℝ) 1) :
    1≤kernel x t ∧ kernel x t≤1/x := by
  have den:=denominator hx hu ht
  obtain ⟨lo,hi⟩:=range_coord ht
  have U:=mul_le_mul_of_nonneg_left hi (show 0≤h x by unfold h;linarith)
  have L:0≤h x*coord t:=mul_nonneg (by unfold h;linarith) (by linarith)
  unfold kernel
  constructor
  · apply (le_div_iff₀ den).2;linarith
  · apply (div_le_div_iff₀ den hx).2;unfold h at *;linarith

/-- Valid everywhere in the edge interval, even far from x=1. -/
theorem tail_bounds {x:ℝ} (hx:0<x) (hu:x<1) (n:ℕ) :
    moment n≤tailMoment x n ∧ tailMoment x n≤(1/x)*moment n := by
  have ci:IntervalIntegrable (fun t=>coord t^n) volume 0 1:=(coord_cont.pow n).intervalIntegrable ..
  have ki:IntervalIntegrable (fun t=>coord t^n*kernel x t) volume 0 1:=
    ((coord_cont.pow n).continuousOn.mul (cont_kernel hx hu)).intervalIntegrable
  unfold tailMoment moment
  constructor
  · apply intervalIntegral.integral_mono_on zero_le_one ci ki
    intro t ht
    have nonneg:0≤coord t^n:=by unfold coord;positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (kernel_bounds hx hu ht).1 nonneg
  · rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one ki (ci.const_mul _)
    intro t ht
    have nonneg:0≤coord t^n:=by unfold coord;positivity
    simpa only [mul_comm (1/x)] using mul_le_mul_of_nonneg_left (kernel_bounds hx hu ht).2 nonneg

theorem inward_domain : ∀ᶠ x:ℝ in 𝓝[<] 1,0<x ∧ x<1 := by
  have lim : Tendsto (fun x:ℝ=>x) (𝓝[<] 1) (𝓝 1):=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact (lim.eventually_const_lt (by norm_num)).and self_mem_nhdsWithin

theorem remainder_limit (n:ℕ) :
    Tendsto (fun x=>tailMoment x n) (𝓝[<] 1) (𝓝 (moment n)) := by
  have lim : Tendsto (fun x:ℝ=>x) (𝓝[<] 1) (𝓝 1):=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have upper:Tendsto (fun x:ℝ=>(1/x)*moment n) (𝓝[<] 1) (𝓝 (moment n)):=by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div lim (by norm_num)).mul_const (moment n)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact inward_domain.mono fun _ hh=>(tail_bounds hh.1 hh.2 n).1
  · exact inward_domain.mono fun _ hh=>(tail_bounds hh.1 hh.2 n).2

theorem coefficient_limit (n:ℕ) :
    Tendsto (fun x=>(ratio x/(7/8)-∑j∈range n,moment j*h x^j)/h x^n) (𝓝[<] 1)
      (𝓝 (moment n)) := by
  apply (remainder_limit n).congr'
  filter_upwards [inward_domain] with x hx
  rw [finite_split hx.1 hx.2 n]
  simp only [mul_comm (h x^_) (moment _),add_sub_cancel_left]
  have E:h x^n ≠ 0:=pow_ne_zero _ (by unfold h;linarith [hx.2])
  field_simp

/-- Identification with the moments at *every* derivative order, not
just a positive alternative fit to low-order data. -/
theorem actual_moments (N:ℕ) : jet N=moment N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have a:=MellinMixedKKInwardJets.inward N
    have b:=coefficient_limit N
    have low (x:ℝ) : (∑j∈range N,jet j*h x^j)=∑j∈range N,moment j*h x^j := by
      apply sum_congr rfl;intro j hj;rw [ih j (mem_range.mp hj)]
    simp only [low] at a
    exact tendsto_nhds_unique a b

/-- True normalized cut in the inward expansion; the residual is bounded
above and below by the *same* observable moment up to the factor 1/x. -/
theorem finite_bars {x:ℝ} (hx:0<x) (hu:x<1) (N:ℕ) :
    h x^N*jet N ≤ ratio x/(7/8) - ∑k∈range N, h x^k*jet k ∧
    ratio x/(7/8) - ∑k∈range N, h x^k*jet k ≤ h x^N*jet N/x := by
  simp only [actual_moments,finite_split hx hu N,add_sub_cancel_left]
  have pos:0≤h x^N:=pow_nonneg (by unfold h;linarith) _
  have w:=tail_bounds hx hu N
  constructor
  · exact mul_le_mul_of_nonneg_left w.1 pos
  · convert mul_le_mul_of_nonneg_left w.2 pos using 1 <;> ring

/-- Exact finite-charge separation, preserving signs of all powers. -/
theorem moment_explicit (n:ℕ) :
    jet n = (1/2:ℝ)^n * ∑k∈range (n+1),(n.choose k:ℝ)/(2*k+1) := by
  rw [actual_moments];unfold moment
  have point (t:ℝ) : coord t^n=(1/2:ℝ)^n *
      ∑k∈range (n+1),(n.choose k:ℝ)*t^(2*k) := by
    unfold coord;rw [show (1+t^2)/2=(1/2)*(t^2+1) by ring,mul_pow,add_pow]
    congr 1
    apply sum_congr rfl;intro k hk
    rw [one_pow,mul_one,pow_mul];ring
  simp only [point,intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl;intro k hk
    rw [intervalIntegral.integral_const_mul,integral_pow]
    push_cast
    simp
    ring
  · intro k hk;exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..

/-- All edge coefficients can be generated with one rational division
per order, instead of re-expanding a long alternating polynomial. -/
theorem recurrence (n:ℕ) :
    (2*((n:ℝ)+1)+1)*jet (n+1) = 1+((n:ℝ)+1)*jet n := by
  simp only [actual_moments]
  have dv (t:ℝ) : HasDerivAt coord t t := by
    have H:=(((hasDerivAt_id t).pow 2).const_add 1).div_const (2:ℝ)
    convert H using 1
    · funext s; simp [coord,Pi.pow_apply]
    · norm_num
  have D (t:ℝ):HasDerivAt (fun t=>t*coord t^(n+1))
      ((2*((n:ℝ)+1)+1)*coord t^(n+1)-((n:ℝ)+1)*coord t^n) t := by
    have H:=(hasDerivAt_id t).mul ((dv t).pow (n+1))
    convert H using 1
    · funext v;simp only [Pi.mul_apply,Pi.pow_apply,id_eq]
    · simp [Pi.pow_apply,id_eq,pow_succ,coord];ring
  have A:IntervalIntegrable (fun t:ℝ=>(2*((n:ℝ)+1)+1)*coord t^(n+1)) volume 0 1:=
    (continuous_const.mul (coord_cont.pow _)).intervalIntegrable ..
  have B:IntervalIntegrable (fun t:ℝ=>((n:ℝ)+1)*coord t^n) volume 0 1:=
    (continuous_const.mul (coord_cont.pow _)).intervalIntegrable ..
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _=>D t) (A.sub B)
  rw [intervalIntegral.integral_sub A B,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at E
  unfold moment
  have o:coord 1=1:=by norm_num [coord]
  rw [o,one_pow,one_mul,zero_mul,sub_zero] at E
  linarith

#print axioms actual_moments
#print axioms recurrence
end
end AdS4CFT3.MellinMixedKKPositiveEdgeData
