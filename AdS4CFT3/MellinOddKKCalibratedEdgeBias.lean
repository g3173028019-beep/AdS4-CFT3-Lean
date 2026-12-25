import AdS4CFT3.MellinMixedKKThreeRowBinBound
/-!
# Signed boundary layer of the three-row finite-shell predictor

The shell-estimated quadratic coefficients are larger than the continuum
ones. Their positive drift competes with the positive omitted cubic-and-
higher optical tail. In the layer m(1−x)^2→r the true signed relative-density
bias divided by (1−x)/m tends to 1/3−12r/35. The contact density's vanishing
supplies an additional √(1−x) for the dimensional density. This is the
bias of an explicitly defined estimator, not the actual unresolved
finite-shell interior CFT weight.
-/
namespace AdS4CFT3.MellinOddKKCalibratedEdgeBias
open Real Filter Finset Set
open scoped Topology
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKAllEdgeOrders (ratio y q)
open MellinMixedKKOpticalMoments (tailMoment)
open MellinMixedKKPhysicalChargeDensity
open MellinOddKKEdgeCalibratedJets
noncomputable section

/-- Signed difference before restoring the vanishing optical prefactor. -/
def mismatch (m:ℕ) (x:ℝ) : ℝ := seriesPart (calibrated m) 3 x - ratio x/(7/8)

theorem cubic_tail {x:ℝ} (hx:0<x) (hu:x<1) :
    ratio x/(7/8)=seriesPart jet 3 x+h x^3*tailMoment x 3 := by
  simpa only [seriesPart,MellinMixedKKPositiveEdgeData.actual_moments] using
    MellinMixedKKOpticalMoments.finite_split hx hu 3

theorem exact_bias (m:ℕ) {x:ℝ} (hx:0<x) (hu:x<1) :
    mismatch m x=h x*δ₁ m+h x^2*δ₂ m-h x^3*tailMoment x 3 := by
  obtain ⟨a,b,c⟩:=physical_three m
  unfold mismatch
  rw [cubic_tail hx hu]
  unfold seriesPart
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,one_mul,a,b,c]
  ring

theorem physical_bias (m:ℕ) {x:ℝ} (hx:0<x) (hu:x<1) :
    predicted (calibrated m) 3 x-physical x=K*x^6*y x*mismatch m x := by
  rw [physical_ratio hx hu]
  unfold predicted mismatch;ring

theorem δ₁_scaled:Tendsto (fun m:ℕ=>(m:ℝ)*δ₁ m) atTop (𝓝 (1/3)) := by
  have z:Tendsto (fun m:ℕ=>1/(m:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  let f:=fun t:ℝ=>2/(3*(2+3*t))
  have c:ContinuousAt f 0:=by unfold f;fun_prop (disch:=norm_num)
  have Z:f 0=1/3:=by norm_num [f]
  have E:=c.tendsto.comp z
  rw [Z] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have p:0<(m:ℝ):=by exact_mod_cast hm
  unfold f δ₁
  simp only [Function.comp_def];field_simp (disch:=positivity)

theorem δ₂_scaled:Tendsto (fun m:ℕ=>(m:ℝ)*δ₂ m) atTop (𝓝 (13/15)) := by
  have z:Tendsto (fun m:ℕ=>1/(m:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  let f:=fun t:ℝ=>(104+318*t+241*t^2)/(15*(2+t)*(2+3*t)^2)
  have c:ContinuousAt f 0:=by unfold f;fun_prop (disch:=norm_num)
  have Z:f 0=13/15:=by norm_num [f]
  have E:=c.tendsto.comp z
  rw [Z] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have p:0<(m:ℝ):=by exact_mod_cast hm
  unfold f δ₂
  simp only [Function.comp_def];field_simp (disch:=positivity)

theorem vanish (f:ℕ→ℝ) {v:ℝ}
    (H:Tendsto (fun m:ℕ=>(m:ℝ)*f m) atTop (𝓝 v)) :
    Tendsto f atTop (𝓝 0) := by
  have E:=H.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply E.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have nz:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
  change (m:ℝ)*f m/m=f m
  field_simp

theorem gap_zero {x:ℕ→ℝ} (hx:Tendsto x atTop (𝓝[<] 1)) :
    Tendsto (fun m=>h (x m)) atTop (𝓝 0):=MellinMixedKKInwardJets.h_zero.comp hx

theorem true_cubic {x:ℕ→ℝ} (hx:Tendsto x atTop (𝓝[<] 1)) :
    Tendsto (fun m=>tailMoment (x m) 3) atTop (𝓝 (12/35)) := by
  have c:MellinMixedKKOpticalMoments.moment 3=12/35:=by
    rw [←MellinMixedKKPositiveEdgeData.actual_moments]
    exact MellinMixedKKInwardJets.first_six.2.2.2.1
  simpa only [Function.comp_def,c] using (MellinMixedKKPositiveEdgeData.remainder_limit 3).comp hx

theorem layer {x:ℕ→ℝ} {r:ℝ} (hx:Tendsto x atTop (𝓝[<] 1))
    (scale:Tendsto (fun m:ℕ=>(m:ℝ)*h (x m)^2) atTop (𝓝 r)) :
    Tendsto (fun m:ℕ=>(m:ℝ)*mismatch m (x m)/h (x m)) atTop (𝓝 (1/3-(12/35)*r)) := by
  have D:=δ₁_scaled.add ((gap_zero hx).mul δ₂_scaled)
  have E:=D.sub (scale.mul (true_cubic hx))
  simp only [zero_mul,add_zero,mul_comm r] at E
  apply E.congr'
  filter_upwards [hx.eventually MellinMixedKKPositiveEdgeData.inward_domain] with m hm
  have pos:0<h (x m):=by unfold h;linarith [hm.2]
  change _=(m:ℝ)*mismatch m (x m)/h (x m)
  rw [exact_bias m hm.1 hm.2]
  apply (eq_div_iff pos.ne').2;ring

theorem sqrt_contact {x:ℝ} (hx:0<x) (hu:x<1) :
    y x / sqrt (h x) = sqrt (1+x) := by
  have hh:0<h x:=by unfold h;linarith
  unfold y
  rw [show q x=h x*(1+x) by unfold q h;ring,sqrt_mul hh.le]
  exact mul_div_cancel_left₀ _ (sqrt_pos.mpr hh).ne'

/-- Dimensional density version of the signed crossover; it explicitly
keeps the square-root vanishing of contact phase space. -/
theorem physical_layer {x:ℕ→ℝ} {r:ℝ} (hx:Tendsto x atTop (𝓝[<] 1))
    (scale:Tendsto (fun m:ℕ=>(m:ℝ)*h (x m)^2) atTop (𝓝 r)) :
    Tendsto (fun m:ℕ=>(m:ℝ)*(predicted (calibrated m) 3 (x m)-physical (x m))/
      (h (x m)*sqrt (h (x m)))) atTop (𝓝 (K*sqrt 2*(1/3-(12/35)*r))) := by
  have xlim:Tendsto x atTop (𝓝 1) :=hx.mono_right nhdsWithin_le_nhds
  have root:Tendsto (fun m=>sqrt (1+x m)) atTop (𝓝 (sqrt 2)) := by
    simpa only [Function.comp_def,one_add_one_eq_two] using
      continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(1:ℝ))).add xlim)
  have E:=(((xlim.pow 6).const_mul K).mul root).mul (layer hx scale)
  rw [one_pow,mul_one] at E
  apply E.congr'
  filter_upwards [hx.eventually MellinMixedKKPositiveEdgeData.inward_domain] with m hm
  rw [physical_bias m hm.1 hm.2,←sqrt_contact hm.1 hm.2]
  ring

#print axioms layer
#print axioms physical_layer
end
end AdS4CFT3.MellinOddKKCalibratedEdgeBias
