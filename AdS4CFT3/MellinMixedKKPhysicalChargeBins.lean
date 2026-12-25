import AdS4CFT3.MellinMixedKKPhysicalChargeDensity
import AdS4CFT3.MellinMixedKKOpticalBetaRemainder
import AdS4CFT3.MellinMixedKKLogarithmicTail
/-!
# Reconstruct true physical KK charge-window masses with uniform control

For an arbitrary physical bin a≤x≤b, the finite inward-jet estimator
has integrated truncation bias at most

  K·c_N·120/[(N+1)(N+2)...(N+6)],    K=224/(5π).

This comes from the vanishing physical contact prefactor at x=0, where
the bare ratio has a logarithm. If measured finite-shell estimates of
the first N jets all have absolute error ≤ε, the additional integrated
forward error is at most K ε/6, independent of N. These are statements
about the actual 11D charge bins in x, not the auxiliary angular
moment representation. Finite CFT uncertainty is an explicit hypothesis.
-/
namespace AdS4CFT3.MellinMixedKKPhysicalChargeBins
open Real Filter Finset Set MeasureTheory
open scoped Topology Interval
open MellinMixedKKInwardJets (jet)
open MellinMixedKKPhysicalChargeDensity
open MellinMixedKKOpticalBetaRemainder (fifth weight)
noncomputable section

def trueMass (a b:ℝ):ℝ:=∫x in a..b,physical x
def estimate (c:ℕ→ℝ) (N:ℕ) (a b:ℝ):ℝ:=∫x in a..b,predicted c N x

theorem truncation {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) (N:ℕ) :
    0≤trueMass a b-estimate jet N a b ∧
    trueMass a b-estimate jet N a b≤K*jet N*fifth N := by
  have ii:IntervalIntegrable (fun x=>physical x-predicted jet N x) volume a b:=
    (physical_integrable a b).sub ((predicted_cont jet N).intervalIntegrable ..)
  have bound (t:ℝ) (ht:t∈Set.Icc a b):=pointwise (x:=t) ⟨ha.trans ht.1,ht.2.trans hb⟩ N
  unfold trueMass estimate
  rw [←intervalIntegral.integral_sub (physical_integrable a b) ((predicted_cont jet N).intervalIntegrable ..)]
  refine ⟨intervalIntegral.integral_nonneg hab (fun x hx=>(bound x hx).1),?_⟩
  have H:=intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x=>physical x-predicted jet N x)
    (g:=fun x=>K*jet N*weight 5 N x) hab ii
    ((MellinMixedKKOpticalBetaRemainder.integrable ..).const_mul _)
    (fun t ht=>by simpa only [weight,mul_assoc] using (bound t ht).2)
  rw [intervalIntegral.integral_const_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_left (MellinMixedKKOpticalBetaRemainder.bin_le ha hab hb N)
    (mul_nonneg K_pos.le (jet_nonneg N)))

/-- Full input-error propagation using the analytic optical prefactor.
Even if a bin boundary moves with twist, no new denominator appears. -/
theorem measurement {c d:ℕ→ℝ} {N:ℕ} {ε a b:ℝ} (he:0≤ε)
    (ha:0≤a) (hab:a≤b) (hb:b≤1) (data:∀k,k<N→|c k-d k|≤ε) :
    |estimate c N a b-estimate d N a b|≤K*ε/6 := by
  unfold estimate
  rw [←intervalIntegral.integral_sub ((predicted_cont c N).intervalIntegrable ..)
    ((predicted_cont d N).intervalIntegrable ..)]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  have p:0≤K*ε:=mul_nonneg K_pos.le he
  have hI:=intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun x=>|predicted c N x-predicted d N x|) (g:=fun x=>K*ε*x^5)
    hab (((predicted_cont c N).sub (predicted_cont d N)).abs.intervalIntegrable ..)
    ((continuous_const.mul (continuous_id.pow 5)).intervalIntegrable ..)
    (fun t ht=>input_error he ⟨ha.trans ht.1,ht.2.trans hb⟩ data)
  rw [intervalIntegral.integral_const_mul,integral_pow] at hI
  apply hI.trans
  norm_num1
  have x0:0≤a^6:=by positivity
  have x1:b^6≤1:=pow_le_one₀ (ha.trans hab) hb
  nlinarith [mul_nonneg p x0,mul_le_mul_of_nonneg_left x1 p]

theorem total_error {c:ℕ→ℝ} {N:ℕ} {ε a b:ℝ} (he:0≤ε)
    (ha:0≤a) (hab:a≤b) (hb:b≤1) (data:∀k,k<N→|c k-jet k|≤ε) :
    |estimate c N a b-trueMass a b|≤K*ε/6+K*jet N*fifth N := by
  have H:=truncation ha hab hb N
  have T:=abs_sub_le (estimate c N a b) (estimate jet N a b) (trueMass a b)
  rw [abs_sub_comm (estimate jet N a b) (trueMass a b),abs_of_nonneg H.1] at T
  exact T.trans (add_le_add (measurement he ha hab hb data) H.2)

/-- Explicit seventh-order envelope for sufficiently high resolution.
The extra inverse power comes from the nonuniform endpoint logarithm,
via c_N=(1+O(1/N))/N. -/
theorem seventh {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) {N:ℕ} (hN:3≤N) :
    trueMass a b-estimate jet N a b≤240*K/(N:ℝ)^7 := by
  have pos:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hn:(1:ℝ)≤N:=by exact_mod_cast (show 1≤N by omega)
  have v:jet N≤2/(N:ℝ):=by
    apply (MellinMixedKKLogarithmicTail.physical_bar N hN).2.trans
    field_simp (disch:=positivity);nlinarith
  have cap:fifth N≤120/(N:ℝ)^6 := by
    apply (MellinMixedKKOpticalBetaRemainder.sixth_order N).trans
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ pos.le (le_add_of_nonneg_right zero_le_one) 6)
  have H:=mul_le_mul v cap (MellinMixedKKOpticalBetaRemainder.positive N).le (by positivity)
  apply (truncation ha hab hb N).2.trans
  calc
    K*jet N*fifth N = K*(jet N*fifth N):=mul_assoc .. 
    _ ≤ K*((2/(N:ℝ))*(120/(N:ℝ)^6)):=mul_le_mul_of_nonneg_left H K_pos.le
    _ = _ := by ring

/-- One limit with bin boundaries, input charge cutoff, and twist all
varying. The certificate needs only a uniform o(1) error on the used
jets, not exponential accuracy, for this *forward* physical observable. -/
theorem moving_bins {data:ℕ→ℕ→ℝ} {N:ℕ→ℕ} {a b ε:ℕ→ℝ}
    (H:∀m,0≤a m ∧ a m≤b m ∧ b m≤1)
    (bound:∀ᶠ m in atTop,0≤ε m ∧ ∀k,k<N m→|data m k-jet k|≤ε m)
    (hN:Tendsto N atTop atTop) (eps:Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m=>estimate (data m) (N m) (a m) (b m)-trueMass (a m) (b m))
      atTop (𝓝 0) := by
  have nm:Tendsto (fun m=>(N m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hN
  have tin:Tendsto (fun m=>240*K/(N m:ℝ)^7) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n:=7) (by norm_num)).comp nm)
  have all:Tendsto (fun m=>K*ε m/6+240*K/(N m:ℝ)^7) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_div,add_zero] using ((eps.const_mul K).div_const 6).add tin
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds all
  · exact .of_forall fun _=>abs_nonneg _
  · filter_upwards [bound,hN.eventually (eventually_ge_atTop 3)] with m e hm
    obtain ⟨ha,hab,hb⟩:=H m
    have T:=abs_sub_le (estimate (data m) (N m) (a m) (b m)) (estimate jet (N m) (a m) (b m))
      (trueMass (a m) (b m))
    have B:=truncation ha hab hb (N m)
    rw [abs_sub_comm (estimate jet (N m) (a m) (b m)) _,abs_of_nonneg B.1] at T
    exact T.trans (add_le_add (measurement e.1 ha hab hb e.2) (seventh ha hab hb hm))

#print axioms seventh
#print axioms moving_bins
end
end AdS4CFT3.MellinMixedKKPhysicalChargeBins
