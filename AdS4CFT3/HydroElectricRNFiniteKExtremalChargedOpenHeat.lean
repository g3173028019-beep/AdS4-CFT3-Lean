import AdS4CFT3.HydroElectricRNFiniteKExtremalChargedOpenHeatExact
/-! Actual causal first-frequency jet and DC heat value at charged extremality. -/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
theorem actual_ext_charged_open_heat_first_jet {μ c b:ℝ} (ma:μ^2=3) (angle:c^2+b^2=1)
    (c0:c≠0) (b0:b≠0) (Zx Zy:ℂ):
    Tendsto (fun s=>extOpenQX μ c b Zx Zy s/s) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (12*extremalReactive*Zx))∧
    Tendsto (fun s=>extOpenQY μ c b Zx Zy s/s) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (12*extremalReactive*Zy)):=by
  let L:=𝓝[closedRight∩({0}ᶜ:Set ℂ)] (0:ℂ)
  let G:=thresholdOpticalGreen
  let Iq:=thresholdOpticalIncoherent
  let ρ:=extremalReactive
  have S:Tendsto (fun s:ℂ=>s) L (𝓝 0):=nhdsWithin_le_nhds
  have Z:(0:ℂ)∈closedRight:=by simp [closedRight]
  have F:L≤𝓝[closedRight] 0:=nhdsWithin_mono _ inter_subset_left
  have GP:Tendsto G L (𝓝 (-1)):=by
    simpa only [threshold_green_zero] using (actual_threshold_optical_Green_regular.2 0 Z).tendsto.mono_left F
  have IP:Tendsto Iq L (𝓝 0):=by
    simpa only [actual_threshold_incoherent_zero] using (actual_threshold_incoherent_closed 0 Z).tendsto.mono_left F
  have A:Tendsto (fun s=>(b:ℂ)^2*s^2-(c:ℂ)^2*G s) L (𝓝 ((c:ℂ)^2)):=by
    have T:=((S.pow 2).const_mul ((b:ℂ)^2)).sub (GP.const_mul ((c:ℂ)^2))
    simpa only [zero_pow (by norm_num:2≠0),mul_zero,mul_neg, mul_one,zero_sub,neg_neg] using T
  have J:Tendsto (fun s=>12*(Iq s/s)*((b:ℂ)^2*s^2-(c:ℂ)^2*G s)) L
      (𝓝 (12*ρ*((c:ℂ)^2))):=(actual_ext_incoherent_first_jet.const_mul 12).mul A
  have H:Tendsto (fun s=>12*(c:ℂ)*(b:ℂ)*s*(Iq s)^2) L (𝓝 0):=by
    simpa only [mul_zero,zero_mul] using ((S.const_mul (12*(c:ℂ)*(b:ℂ))).mul (IP.pow 2))
  have D:=ext_swapped_den_tendsto c b
  have cn:(c:ℂ)≠0:=ofReal_ne_zero.mpr c0
  have TX:=((J.mul_const Zx).add (H.mul_const Zy)).div D (pow_ne_zero 2 cn)
  have TY:=((J.mul_const Zy).sub (H.mul_const Zx)).div D (pow_ne_zero 2 cn)
  have Ex:((12*ρ*((c:ℂ)^2))*Zx+0*Zy)/((c:ℂ)^2)=12*ρ*Zx:=by field_simp [cn] <;>ring
  have Ey:((12*ρ*((c:ℂ)^2))*Zy-0*Zx)/((c:ℂ)^2)=12*ρ*Zy:=by field_simp [cn] <;>ring
  rw [Ex] at TX
  rw [Ey] at TY
  constructor
  · apply TX.congr'
    filter_upwards [self_mem_nhdsWithin] with s X
    exact (actual_ext_charged_heat_scaled ma angle c0 b0 X.1 (by simpa using X.2) Zx Zy).1.symm
  · apply TY.congr'
    filter_upwards [self_mem_nhdsWithin] with s X
    exact (actual_ext_charged_heat_scaled ma angle c0 b0 X.1 (by simpa using X.2) Zx Zy).2.symm

theorem actual_ext_charged_open_heat_DC {μ c b:ℝ} (ma:μ^2=3) (angle:c^2+b^2=1)
    (c0:c≠0) (b0:b≠0) (Zx Zy:ℂ):
    Tendsto (extOpenQX μ c b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0)∧
    Tendsto (extOpenQY μ c b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=by
  let L:=𝓝[closedRight∩({0}ᶜ:Set ℂ)] (0:ℂ)
  have S:Tendsto (fun s:ℂ=>s) L (𝓝 0):=nhdsWithin_le_nhds
  obtain ⟨X,Y⟩:=actual_ext_charged_open_heat_first_jet ma angle c0 b0 Zx Zy
  have TX:Tendsto (fun s=>extOpenQX μ c b Zx Zy s/s*s) L (𝓝 0):=by
    simpa only [mul_zero] using X.mul S
  have TY:Tendsto (fun s=>extOpenQY μ c b Zx Zy s/s*s) L (𝓝 0):=by
    simpa only [mul_zero] using Y.mul S
  constructor
  · apply TX.congr'
    filter_upwards [self_mem_nhdsWithin] with s X
    exact div_mul_cancel₀ _ (by simpa using X.2)
  · apply TY.congr'
    filter_upwards [self_mem_nhdsWithin] with s X
    exact div_mul_cancel₀ _ (by simpa using X.2)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
