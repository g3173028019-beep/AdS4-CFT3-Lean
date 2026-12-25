import AdS4CFT3.MellinOddKKCalibratedEdgeBias
/-!
# Exactly one interior sign reversal for the three-row estimator

The quadratic finite-shell predictor lies below the independent normalized
optical density at small physical charge x, and above it at the very outer
edge. Dividing the signed residual by the positive gap cubed yields a
strictly increasing function of x: the finite-shell drift increases, while
the exact optical tail decreases. This proves a unique crossing rather
than inferring one from a plot or from finitely many charge samples.
-/
namespace AdS4CFT3.MellinOddKKUniqueBiasCrossing
open Real Set Filter Finset MeasureTheory
open scoped Interval Topology
open MellinMixedKKInwardJets (h jet)
open MellinMixedKKAllEdgeOrders (ratio y)
open MellinMixedKKOpticalMoments (kernel coord tailMoment)
open MellinMixedKKPositiveEdgeData (inward_domain remainder_limit actual_moments)
open MellinMixedKKPhysicalChargeDensity
open MellinOddKKEdgeCalibratedJets
open MellinOddKKCalibratedEdgeBias (mismatch exact_bias)
noncomputable section

def score (m:ℕ) (x:ℝ):ℝ:=δ₁ m/h x^2+δ₂ m/h x-tailMoment x 3

theorem factored (m:ℕ) {x:ℝ} (hx:x∈Set.Ioo (0:ℝ) 1) :
    mismatch m x=h x^3*score m x := by
  rw [exact_bias m hx.1 hx.2]
  have nn:h x≠0:=by unfold h;linarith [hx.2]
  unfold score;field_simp [nn]

theorem tail_anti {x z:ℝ} (a:x∈Set.Ioo (0:ℝ) 1) (b:z∈Set.Ioo (0:ℝ) 1) (xz:x≤z) :
    tailMoment z 3≤tailMoment x 3 := by
  unfold tailMoment
  have ci (u:ℝ) (hu:u∈Set.Ioo (0:ℝ) 1):
      IntervalIntegrable (fun t=>coord t^3*kernel u t) volume 0 1:=
    ((MellinMixedKKOpticalMoments.coord_cont.pow 3).continuousOn.mul
      (MellinMixedKKOpticalMoments.cont_kernel hu.1 hu.2)).intervalIntegrable
  apply intervalIntegral.integral_mono_on zero_le_one (ci z b) (ci x a)
  intro t ht
  have cp:0≤coord t:=by unfold coord;positivity
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg cp 3)
  unfold kernel
  apply div_le_div_of_nonneg_left zero_le_one (MellinMixedKKOpticalMoments.denominator a.1 a.2 ht)
  unfold h;nlinarith [mul_le_mul_of_nonneg_right xz cp]

theorem strict (m:ℕ) : StrictMonoOn (score m) (Set.Ioo (0:ℝ) 1) := by
  intro x hx z hz lt
  have xp:0<h x:=by unfold h;linarith [hx.2]
  have zp:0<h z:=by unfold h;linarith [hz.2]
  have hlt:h z<h x:=by unfold h;linarith
  have sq:h z^2<h x^2:=(sq_lt_sq₀ zp.le xp.le).mpr hlt
  have A:=div_lt_div_of_pos_left (δ₁_pos m) (sq_pos_of_pos zp) sq
  have B:=div_lt_div_of_pos_left (δ₂_pos m) zp hlt
  have C:=tail_anti hx hz lt.le
  unfold score;linarith

theorem cont (m:ℕ) : ContinuousOn (mismatch m) (Set.Ioo (0:ℝ) 1) := by
  have L:Continuous (fun x:ℝ=>log (1+y x)):=
    (continuous_const.add y_cont).log (fun x=>by change 1+y x≠0;unfold y;positivity)
  have X:ContinuousOn log (Set.Ioo (0:ℝ) 1):=continuousOn_id.log (fun x hx=>hx.1.ne')
  have base:ContinuousOn (fun x=>(log (1+y x)-log x)/y x) (Set.Ioo (0:ℝ) 1) :=
    (L.continuousOn.sub X).div y_cont.continuousOn
      (fun _ hx=>(MellinMixedKKAllEdgeOrders.ydomain hx.1 hx.2).1.ne')
  have C:ContinuousOn (fun x=>ratio x/(7/8)) (Set.Ioo (0:ℝ) 1):=base.congr
    (fun _ hx=>MellinMixedKKOpticalMoments.true_ratio hx.1 hx.2)
  exact (seriesPart_cont (calibrated m) 3).continuousOn.sub C

theorem score_eq_zero {m:ℕ} {x:ℝ} (hx:x∈Set.Ioo (0:ℝ) 1) :
    score m x=0 ↔ mismatch m x=0 := by
  rw [factored m hx]
  have hp:h x^3≠0:=pow_ne_zero _ (by unfold h;linarith [hx.2])
  simp [hp]

theorem right_positive (m:ℕ):∃b∈Set.Ioo (0:ℝ) 1,0<mismatch m b := by
  have E0:=((tendsto_const_nhds (x:=δ₁ m)).add (MellinMixedKKInwardJets.h_zero.mul_const (δ₂ m))).sub
    ((MellinMixedKKInwardJets.h_zero.pow 2).mul (remainder_limit 3))
  have E:Tendsto (fun x=>δ₁ m+h x*δ₂ m-h x^2*tailMoment x 3) (𝓝[<] 1) (𝓝 (δ₁ m)):=by simpa using E0
  obtain ⟨b,hb,hp⟩:=(inward_domain.and (E.eventually_const_lt (δ₁_pos m))).exists
  refine ⟨b,hb,?_⟩
  rw [exact_bias m hb.1 hb.2]
  have d:0<h b:=by unfold h;linarith [hb.2]
  nlinarith [mul_pos d hp]

theorem lower_log {x:ℝ} (hx:x∈Set.Ioo (0:ℝ) 1) : -log x≤ratio x/(7/8) := by
  rw [MellinMixedKKOpticalMoments.true_ratio hx.1 hx.2]
  have yc:=MellinMixedKKAllEdgeOrders.ydomain hx.1 hx.2
  apply (le_div_iff₀ yc.1).2
  have A:=log_nonpos hx.1.le hx.2.le
  have B:=log_nonneg (show 1≤1+y x by linarith [yc.1])
  nlinarith [mul_le_mul_of_nonneg_left yc.2.1.le (neg_nonneg.mpr A)]

theorem left_negative (m:ℕ) {b:ℝ} (hb:b∈Set.Ioo (0:ℝ) 1) :
    ∃a∈Set.Ioo (0:ℝ) b, mismatch m a<0 := by
  let C:=∑k∈range 3,|calibrated m k|
  have lim:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have plus:∀ᶠ x:ℝ in 𝓝[>] 0,0<x:=self_mem_nhdsWithin
  obtain ⟨a,lo,ab,logneg⟩:=(plus.and
    ((lim.eventually_lt_const hb.1).and
      (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-C))))).exists
  have ha:0<a:=lo
  have dom:a∈Set.Ioo (0:ℝ) 1:=⟨ha,ab.trans hb.2⟩
  have h0:0≤h a:=by unfold h;linarith [dom.2]
  have h1:h a≤1:=by unfold h;linarith
  have cap:seriesPart (calibrated m) 3 a≤C:=by
    apply sum_le_sum;intro k hk
    calc
      _ ≤ |h a^k*calibrated m k|:=le_abs_self _
      _ = h a^k*|calibrated m k|:=by rw [abs_mul,abs_of_nonneg (pow_nonneg h0 k)]
      _ ≤ _:=mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0 h1)
  refine ⟨a,⟨ha,ab⟩,?_⟩
  unfold mismatch
  linarith [lower_log dom]

/-- Unique interior zero of the signed reconstruction bias. -/
theorem unique_crossing (m:ℕ) :
    ∃! x:ℝ,x∈Set.Ioo (0:ℝ) 1 ∧ mismatch m x=0 := by
  obtain ⟨b,hb,pos⟩:=right_positive m
  obtain ⟨a,ha,neg⟩:=left_negative m hb
  have cover:Set.Icc a b⊆Set.Ioo (0:ℝ) 1:=Set.Icc_subset_Ioo ha.1 hb.2
  obtain ⟨x,hx,zero⟩:=intermediate_value_Icc ha.2.le ((cont m).mono cover) (show (0:ℝ)∈
    Set.Icc (mismatch m a) (mismatch m b) from ⟨neg.le,pos.le⟩)
  refine ⟨x,⟨cover hx,zero⟩,?_⟩
  rintro z ⟨hz,eq⟩
  apply (strict m).injOn hz (cover hx)
  rw [(score_eq_zero hz).2 eq,(score_eq_zero (cover hx)).2 zero]

#print axioms unique_crossing
end
end AdS4CFT3.MellinOddKKUniqueBiasCrossing
