import AdS4CFT3.HydroElectricRNFiniteKExtremalChargedOpenHeatFormula
/-! Exact pure charged open-circuit heat response normalized by actual frequency. -/
noncomputable section
set_option maxHeartbeats 140000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
lemma heat_scaled_scalar {s G Iq c b X Y D:ℂ} (s0:s≠0) (D0:D≠0)
    (H:G+1= -s*Iq):
    ((12*Iq*(b^2*s^2-c^2*G)*X+12*c*b*(G+1)^2*Y)/D)/s=
      (12*(Iq/s)*(b^2*s^2-c^2*G)*X+12*c*b*s*Iq^2*Y)/D:=by
  rw [H]
  field_simp [s0,D0] <;>ring

lemma actual_ext_charged_heat_scaled {μ c b:ℝ} (ma:μ^2=3) (angle:c^2+b^2=1)
    (c0:c≠0) (b0:b≠0) {s:ℂ} (S:s∈closedRight) (s0:s≠0) (Zx Zy:ℂ):
    extOpenQX μ c b Zx Zy s/s=
      (12*(thresholdOpticalIncoherent s/s)*((b:ℂ)^2*s^2-(c:ℂ)^2*thresholdOpticalGreen s)*Zx+
        12*(c:ℂ)*(b:ℂ)*s*(thresholdOpticalIncoherent s)^2*Zy)/ThermalAC.denom b c s (thresholdOpticalGreen s)∧
    extOpenQY μ c b Zx Zy s/s=
      (12*(thresholdOpticalIncoherent s/s)*((b:ℂ)^2*s^2-(c:ℂ)^2*thresholdOpticalGreen s)*Zy-
        12*(c:ℂ)*(b:ℂ)*s*(thresholdOpticalIncoherent s)^2*Zx)/ThermalAC.denom b c s (thresholdOpticalGreen s):=by
  have A:b^2+c^2=1:=by rwa [add_comm]
  have D:ThermalAC.denom b c s (thresholdOpticalGreen s)≠0:=ext_threshold_den_nonzero A c0 S
  obtain ⟨X,Y⟩:=actual_ext_charged_open_heat_factor ma angle c0 b0 S Zx Zy
  have μ3:(μ:ℂ)^2=3:=by exact_mod_cast ma
  rw [X,Y,μ3]
  norm_num
  exact ⟨heat_scaled_scalar s0 D (actual_threshold_incoherent_exact S),
    (by
      have F:=heat_scaled_scalar (s:=s) (G:=thresholdOpticalGreen s) (Iq:=thresholdOpticalIncoherent s)
        (c:=(c:ℂ)) (b:=(b:ℂ)) (X:=Zy) (Y:=-Zx) s0 D (actual_threshold_incoherent_exact S)
      simpa only [mul_neg,add_neg_eq_sub] using F)⟩


end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
