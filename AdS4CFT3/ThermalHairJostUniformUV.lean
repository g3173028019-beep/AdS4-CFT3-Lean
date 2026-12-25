import AdS4CFT3.ThermalHairJostUVTransfer

/-!
# A common UV transfer radius for bounded frequency windows

A bound by a single integrable radial envelope controls all solutions
in a compact spectral neighborhood. The two UV scattering data are
therefore approached uniformly, not only pointwise in frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory
open scoped Topology Interval

variable {a d : ℝ} {A B Y J : ℝ→ℂ} {cap : ℝ→ℝ}

lemma Transfer.increment (S : Transfer a A B Y J) (ad : a<d)
    (C0 : ∀ x,0≤cap x) (CI : IntegrableOn cap (Ioi d))
    (M : ∀ x,d<x → coeffCap A B x≤cap x) (half : (∫x in Ioi d,cap x)≤1/2)
    {r s : ℝ} (r0 : d≤r) (rs : r≤s) :
    ‖state Y J s-state Y J r‖≤2*‖state Y J d‖*(∫x in Ioi r,cap x) := by
  let K:=2*‖state Y J d‖
  have k0:0≤K:=mul_nonneg (by norm_num) (norm_nonneg _)
  have bd:=S.bounded_given_tail ad C0 CI M half
  have D:IntervalIntegrable cap volume r s:=(intervalIntegrable_iff_integrableOn_Ioc_of_le rs).mpr
    (CI.mono_set (fun _ e=>r0.trans_lt e.1))
  have I:=norm_sub_le_integral_of_norm_deriv_le_of_le (f:=state Y J) (B:=fun x=>K*cap x) rs
    (fun _ e=>(S.jet (ad.trans_le (r0.trans e.1))).continuousAt.continuousWithinAt)
    (fun _ e=>(S.jet (ad.trans (r0.trans_lt e.1))).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun x e=>(S.growth (ad.trans (r0.trans_lt e.1))).trans (by
      rw [mul_comm K]; exact mul_le_mul (M x (r0.trans_lt e.1)) (bd x (r0.trans e.1.le)) (norm_nonneg _) (C0 x))))
    (D.const_mul K)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le rs] at I
  exact I.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set (CI.mono_set (Ioi_subset_Ioi r0))
    (ae_of_all _ C0) (Eventually.of_forall (fun _ e=>e.1))) k0)

lemma Transfer.uv_error (S : Transfer a A B Y J) (ad : a<d)
    (C0 : ∀ x,0≤cap x) (CI : IntegrableOn cap (Ioi d))
    (M : ∀ x,d<x → coeffCap A B x≤cap x) (half : (∫x in Ioi d,cap x)≤1/2)
    {r : ℝ} (r0 : d≤r) :
    ‖(limUnder atTop Y,limUnder atTop J)-state Y J r‖≤2*‖state Y J d‖*(∫x in Ioi r,cap x) := by
  obtain ⟨u,j⟩:=S.limits
  have T:Tendsto (state Y J) atTop (𝓝 (limUnder atTop Y,limUnder atTop J)):=u.prodMk_nhds j
  exact le_of_tendsto ((T.sub_const _).norm) ((eventually_ge_atTop r).mono (fun s e=>S.increment ad C0 CI M half r0 e))

theorem transfer_uniform_uv {Ω : Set ℂ} {A B Y J : ℂ→ℝ→ℂ} {K : ℝ}
    (F : ∀ z∈Ω,Transfer a (A z) (B z) (Y z) (J z)) (ad : a<d)
    (C0 : ∀ x,0≤cap x) (CI : IntegrableOn cap (Ioi d))
    (M : ∀ z∈Ω,∀ x,d<x → coeffCap (A z) (B z) x≤cap x)
    (half : (∫x in Ioi d,cap x)≤1/2) (base : ∀ z∈Ω,‖state (Y z) (J z) d‖≤K) :
    TendstoUniformlyOn (fun r z=>state (Y z) (J z) r)
      (fun z=>(limUnder atTop (Y z),limUnder atTop (J z))) atTop Ω := by
  have T:Tendsto (fun r : ℝ=>∫x in Ioi r,cap x) atTop (𝓝 0):=tendsto_integral_Ioi_zero tendsto_id
  have t:=T.const_mul (2*K); rw [mul_zero] at t
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε ep
  filter_upwards [eventually_ge_atTop d,t.eventually (Iio_mem_nhds ep)] with r e bound
  intro z hz; rw [dist_eq_norm]
  exact ((F z hz).uv_error ad C0 CI (M z hz) half e).trans_lt
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (base z hz) (by norm_num : (0:ℝ)≤2))
      (setIntegral_nonneg measurableSet_Ioi (fun x _=>C0 x))).trans_lt bound)

#print axioms transfer_uniform_uv
end AdS4CFT3.Scalar.Thermal.Jost
