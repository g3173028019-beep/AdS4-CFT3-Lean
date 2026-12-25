import AdS4CFT3.MellinMixedKKOpticalPositivity
/-!
# Uniform charge-density error in the measured KK coordinate

The positive moment measure has an auxiliary coordinate u∈[1/2,1].
The *measured* charge is x∈[0,1]. To reconstruct a physical x window
one must restore the contact prefactor x^6√(1−x²) and the edge normalization.
Although the normalized ratio diverges logarithmically at x=0, that
prefactor removes its apparent obstruction to a uniform absolute estimate.
This module treats the actual mixed density, not a histogram in u.
-/
namespace AdS4CFT3.MellinMixedKKPhysicalChargeDensity
open Real Filter Finset Set MeasureTheory
open scoped Interval Topology
open MellinMixedKKAllEdgeOrders (y q ratio)
open MellinMixedKKInwardJets (h jet)
open MellinMixedKKPositiveEdgeData (actual_moments finite_bars)
noncomputable section

/-- Exact normalization left after restoring the 11D contact density
and the independent edge factor 7/8. -/
def K:ℝ:=224/(5*π)

def physical (x:ℝ):ℝ:=K*x^6*(log (1+y x)-log x)
def contact (x:ℝ):ℝ:=256/(5*π)*x^6*y x
def seriesPart (c:ℕ→ℝ) (N:ℕ) (x:ℝ):ℝ:=∑k∈range N,(h x)^k*c k
def predicted (c:ℕ→ℝ) (N:ℕ) (x:ℝ):ℝ:=K*x^6*y x*seriesPart c N x

theorem K_pos:0<K:=by unfold K;positivity

theorem y_cont:Continuous y:=by unfold y q;fun_prop
theorem seriesPart_cont (c:ℕ→ℝ) (N:ℕ):Continuous (seriesPart c N):=by unfold seriesPart h;fun_prop
theorem predicted_cont (c:ℕ→ℝ) (N:ℕ):Continuous (predicted c N):=by
  unfold predicted
  exact (((continuous_const.mul (continuous_id.pow 6)).mul y_cont).mul (seriesPart_cont c N))

theorem physical_integrable (a b:ℝ):IntervalIntegrable physical volume a b:=by
  have L:Continuous (fun x:ℝ=>log (1+y x)) :=
    (continuous_const.add y_cont).log (fun x=>by change 1+y x≠0; unfold y; positivity)
  have R:IntervalIntegrable (fun x:ℝ=>log (1+y x)-log x) volume a b:=
    (L.intervalIntegrable ..).sub intervalIntegral.intervalIntegrable_log'
  exact R.continuousOn_mul (continuous_const.mul (continuous_id.pow 6)).continuousOn

theorem physical_ratio {x:ℝ} (hx:0<x) (hu:x<1) :
    physical x = K*x^6*y x*(ratio x/(7/8)) := by
  rw [MellinMixedKKOpticalMoments.true_ratio hx hu]
  have yp:=(MellinMixedKKAllEdgeOrders.ydomain hx hu).1
  unfold physical;field_simp [yp.ne']

theorem normalized {x:ℝ} (hx:0<x) (hu:x<1) :
    physical x=contact x*ratio x := by
  rw [physical_ratio hx hu]
  unfold K contact;ring

theorem jet_nonneg (n:ℕ) : 0≤jet n := by
  rw [actual_moments];exact MellinMixedKKOpticalMoments.moment_nonneg n

theorem jet_le_one (n:ℕ):jet n≤1:=by
  induction n with
  | zero =>exact MellinMixedKKInwardJets.first_six.1.le
  | succ n ih => exact (MellinMixedKKOpticalPositivity.neighbor n).2.le.trans ih

theorem y_bounds (x:ℝ):0≤y x ∧ y x≤1 := by
  unfold y q;exact ⟨sqrt_nonneg _,(sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg x]⟩)⟩

/-- Full physical density error. The N-dependent residual remains
weighted by x^5(1−x)^N, permitting sharp integrated-bin estimates. -/
theorem pointwise {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1) (N:ℕ) :
    0≤physical x-predicted jet N x ∧
    physical x-predicted jet N x ≤ K*jet N*x^5*(1-x)^N := by
  rcases hx with ⟨lo,hi⟩
  rcases lo.eq_or_lt with rfl|xp
  · simp [physical,predicted]
  rcases hi.eq_or_lt with rfl|xu
  · have y1:y 1=0:=by norm_num [y,q]
    simp [physical,predicted,y1]
    positivity [K_pos,jet_nonneg N]
  have b:=finite_bars xp xu N
  have pos:0≤K*x^6*y x:=by positivity [K_pos,(y_bounds x).1]
  have hp:0≤(h x)^N:=pow_nonneg (by unfold h;linarith) _
  have jp:=jet_nonneg N
  rw [physical_ratio xp xu];unfold predicted seriesPart
  rw [←mul_sub]
  refine ⟨mul_nonneg pos ((mul_nonneg hp jp).trans b.1),?_⟩
  calc
    _ ≤ (K*x^6*y x)*(h x^N*jet N/x):=mul_le_mul_of_nonneg_left b.2 pos
    _ = (K*jet N*x^5*(1-x)^N)*y x:=by unfold h;field_simp [xp.ne']
    _ ≤ _:=mul_le_of_le_one_right (by positivity [K_pos,sub_nonneg.mpr hi]) (y_bounds x).2

/-- Errors in the measured finite-twist moments propagate linearly to
the physical forward transform, as opposed to inverse moment tomography.
There is no exponentially growing coefficient in this forward bound. -/
theorem input_error {c d:ℕ→ℝ} {N:ℕ} {ε x:ℝ} (he:0≤ε)
    (hx:x∈Set.Icc (0:ℝ) 1) (data:∀k,k<N→|c k-d k|≤ε) :
    |predicted c N x-predicted d N x| ≤ K*ε*x^5 := by
  rcases hx with ⟨lo,hi⟩
  rcases lo.eq_or_lt with rfl|xp
  · simp [predicted]
  have hh:0≤h x:=by unfold h;linarith
  have pos:0≤K*x^6*y x:=by positivity [K_pos,(y_bounds x).1]
  have G:=geom_sum_mul (h x) N
  have cap:(∑j∈range N,h x^j)*x≤1:=by
    have X:h x-1= -x:=by unfold h;ring
    rw [X,mul_neg] at G;linarith [pow_nonneg hh N]
  unfold predicted seriesPart
  rw [←mul_sub,abs_mul,abs_of_nonneg pos,←sum_sub_distrib]
  have S:=Finset.abs_sum_le_sum_abs (fun i=>h x^i*c i-h x^i*d i) (range N)
  have H:(∑i∈range N,|h x^i*c i-h x^i*d i|)≤(∑i∈range N,h x^i)*ε:=by
    rw [sum_mul]
    apply sum_le_sum;intro i hi
    rw [←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hh i)]
    exact mul_le_mul_of_nonneg_left (data i (mem_range.mp hi)) (pow_nonneg hh i)
  calc
    _ ≤ K*x^6*y x*((∑j∈range N,h x^j)*ε):=mul_le_mul_of_nonneg_left (S.trans H) pos
    _ = (K*ε*x^5)*(y x*((∑j∈range N,h x^j)*x)):=by ring
    _ ≤ _:=by
      apply mul_le_of_le_one_right (by positivity [K_pos])
      exact (mul_le_mul_of_nonneg_left cap (y_bounds x).1).trans (by simpa using (y_bounds x).2)

#print axioms pointwise
#print axioms input_error
end
end AdS4CFT3.MellinMixedKKPhysicalChargeDensity
