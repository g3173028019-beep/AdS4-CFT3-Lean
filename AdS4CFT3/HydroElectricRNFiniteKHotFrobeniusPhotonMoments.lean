import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonWeightedMoment
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro HomogeneousStatic HomogeneousOptical HotDarboux

lemma photon_joint_weighted_optical_limit {a:ℝ} (ha:0≤a) (hot:a<3) (n:ℕ):
    Tendsto (fun p=>weightedOpticalMoment a n (photonJointY a ha hot p)) (𝓝 photonBase)
      (𝓝 (weightedOpticalMoment a n (staticX a))):=by
  let w:=fun u:ℝ=>(u:ℂ)^n*staticX a u
  have W:ContinuousOn w (Icc 0 1):=((Complex.continuous_ofReal.pow n).mul (staticX_C a)).continuousOn
  have B:∀u∈Icc (0:ℝ) 1,‖w u‖≤1+|gamma a|:=by
    intro u U
    have P:‖(u:ℂ)^n‖≤1:=by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg U.1]
      exact pow_le_one₀ U.1 U.2
    unfold w
    rw [norm_mul]
    exact (mul_le_mul P (staticX_bound a U) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact photon_joint_weighted_moment_limit ha hot W B

lemma photon_joint_ordinary_limit {a:ℝ} (ha:0≤a) (hot:a<3):
    Tendsto (fun p=>∫u in (0:ℝ)..1,photonJointY a ha hot p u) (𝓝 photonBase)
      (𝓝 (∫u in (0:ℝ)..1,staticX a u)):=by
  simpa only [one_mul] using photon_joint_weighted_moment_limit ha hot
    (w:=fun _=>1) continuousOn_const (M:=1) (fun _ _=>by simp)

lemma photon_joint_bracket_limit {a:ℝ} (ha:0≤a) (hot:a<3):
    Tendsto (fun p=>photonFrequencyBracket a (photonJointY a ha hot p)) (𝓝 photonBase)
      (𝓝 (-(opticalIncoherentResidue a))):=by
  have H:= (photon_joint_field_continuousAt ha hot (show (1:ℝ)∈Icc 0 1 by norm_num)).tendsto
  change Tendsto (fun p=>photonJointY a ha hot p 1) (𝓝 photonBase)
    (𝓝 (photonJointY a ha hot photonBase 1)) at H
  rw [photon_joint_base_field ha hot (show (1:ℝ)∈Icc 0 1 by norm_num)] at H
  have M:=photon_joint_ordinary_limit ha hot
  have T:Tendsto (fun p=>photonFrequencyBracket a (photonJointY a ha hot p)) (𝓝 photonBase)
      (𝓝 (1-2*(1-(gamma a:ℂ))*staticX a 1-2*(gamma a:ℂ)*(∫u in (0:ℝ)..1,staticX a u))):=
    ((tendsto_const_nhds (x:=(1:ℂ))).sub (H.const_mul (2*(1-(gamma a:ℂ))))).sub
      (M.const_mul (2*(gamma a:ℂ)))
  rw [optical_frequency_coeff a] at T
  exact T

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
