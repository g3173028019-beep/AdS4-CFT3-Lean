import AdS4CFT3.HydroElectricRNFiniteKExtremalChargedOpenHeat
/-!
# First nonzero Hall jets of actual extremal charged open transport
In the dyonic extremal state with finite c and b, the
off-diagonal open voltage is cubic in s and the off-diagonal
open heat response is quartic in s. This stronger statement
uses the exact magnetization-subtracted heat factor (G+1)^2,
not just the vanishing of the ordinary DC Hall value.
The normalized ζ_y source is held fixed and ζ_x=0.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma actual_ext_open_hall_scaled {μ c b:ℝ} (ma:μ^2=3) (angle:c^2+b^2=1)
    (c0:c≠0) (b0:b≠0) {s:ℂ} (S:s∈closedRight) (s0:s≠0) (Z:ℂ):
    extOpenEX μ c b 0 Z s/s^3=
      -2*(μ:ℂ)*(b:ℂ)*(thresholdOpticalIncoherent s/s)*Z/
        ThermalAC.denom b c s (thresholdOpticalGreen s)∧
    extOpenQX μ c b 0 Z s/s^4=
      12*(c:ℂ)*(b:ℂ)*(thresholdOpticalIncoherent s/s)^2*Z/
        ThermalAC.denom b c s (thresholdOpticalGreen s):=by
  have A:b^2+c^2=1:=by rwa [add_comm]
  have D:ThermalAC.denom b c s (thresholdOpticalGreen s)≠0:=
    ext_threshold_den_nonzero A c0 S
  have μ3:(μ:ℂ)^2=3:=by exact_mod_cast ma
  obtain ⟨E,_⟩:=actual_ext_open_voltage_factor angle c0 b0 μ S 0 Z
  obtain ⟨Q,_⟩:=actual_ext_charged_open_heat_factor ma angle c0 b0 S 0 Z
  constructor
  · rw [E]
    simp only [mul_zero,zero_add]
    field_simp [s0,D] <;>ring
  · rw [Q,actual_threshold_incoherent_exact S,μ3]
    simp only [mul_zero,zero_add]
    field_simp [s0,D] <;>ring

theorem actual_ext_open_hall_first_nonzero_jets {μ c b:ℝ} (ma:μ^2=3) (angle:c^2+b^2=1)
    (c0:c≠0) (b0:b≠0) (Z:ℂ):
    Tendsto (fun s=>extOpenEX μ c b 0 Z s/s^3) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (-2*(μ:ℂ)*(b:ℂ)*extremalReactive*Z/(c:ℂ)^2))∧
    Tendsto (fun s=>extOpenQX μ c b 0 Z s/s^4) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (12*(b:ℂ)*extremalReactive^2*Z/(c:ℂ))):=by
  have cn:(c:ℂ)≠0:=ofReal_ne_zero.mpr c0
  have D:=ext_swapped_den_tendsto c b
  have F:=(actual_ext_incoherent_first_jet.const_mul (-2*(μ:ℂ)*(b:ℂ))).mul_const Z
  have E:=F.div D (pow_ne_zero 2 cn)
  have H:=(((actual_ext_incoherent_first_jet.pow 2).const_mul (12*(c:ℂ)*(b:ℂ))).mul_const Z).div D (pow_ne_zero 2 cn)
  have R:12*(c:ℂ)*(b:ℂ)*extremalReactive^2*Z/(c:ℂ)^2=
      12*(b:ℂ)*extremalReactive^2*Z/(c:ℂ):=by field_simp [cn] <;>ring
  rw [R] at H
  constructor
  · apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    exact (actual_ext_open_hall_scaled ma angle c0 b0 S.1 (by simpa using S.2) Z).1.symm
  · apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    exact (actual_ext_open_hall_scaled ma angle c0 b0 S.1 (by simpa using S.2) Z).2.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
