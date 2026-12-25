import AdS4CFT3.HydroElectricRNFiniteKHotPhotonJointUnit
import AdS4CFT3.HydroElectricRNFiniteKHotPhotonStaticMoments
/-!
# Genuine normalized photon moment limits at simultaneous hot (K,s)→0

The true unit-source negative-root solution has a uniform
eventual radial bound and tends to the static polynomial.
Consequently the horizon trace, ordinary moment and two
weighted static Wronskian moments converge on arbitrary
closed-causal parameter paths. The frequency coefficient
is the already physical incoherent coefficient −(1−γ)².
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open HotJoint HotShearHydro HomogeneousStatic HomogeneousOptical

lemma staticX_bound (a:ℝ) {u:ℝ} (U:u∈Icc (0:ℝ) 1):‖staticX a u‖≤1+|gamma a|:=by
  unfold staticX
  have P:=norm_sub_le (1:ℂ) ((gamma a:ℂ)*(u:ℂ))
  simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg U.1] at P
  have Q:|gamma a| * u ≤ |gamma a|:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left U.2 (abs_nonneg (gamma a))
  linarith

lemma weightedOptical_joint_moment_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated] {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0)) (S:∀ᶠ i in l,s i∈closedRight) (n:ℕ):
    Tendsto (fun i=>weightedOpticalMoment a n (photonUnit a (K i) ha hot (s i))) l
      (𝓝 (weightedOpticalMoment a n (staticX a))):=by
  let F:=fun u:ℝ=>(u:ℂ)^n*staticX a u
  have FC:Continuous F:=(Complex.continuous_ofReal.pow n).mul (staticX_C a)
  have C0:0≤1+|gamma a|:=by positivity
  have cap:∀u∈Icc (0:ℝ) 1,‖F u‖≤1+|gamma a|:=by
    intro u U
    have P:‖(u:ℂ)^n‖≤1:=by
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg U.1]
      exact pow_le_one₀ U.1 U.2
    unfold F
    rw [norm_mul]
    exact (mul_le_mul P (staticX_bound a U) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact photonUnit_weighted_moment_limit ha hot KL SL S F FC C0 cap

lemma ordinaryOptical_joint_moment_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated] {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0)) (S:∀ᶠ i in l,s i∈closedRight):
    Tendsto (fun i=>∫u in (0:ℝ)..1,photonUnit a (K i) ha hot (s i) u) l
      (𝓝 (∫u in (0:ℝ)..1,staticX a u)):=by
  have T:=photonUnit_weighted_moment_limit ha hot KL SL S (fun _=>1) continuous_const
    (show 0≤(1:ℝ) by norm_num) (fun _ _=>by simp)
  simpa only [one_mul] using T

def photonFrequencyBracket (a:ℝ) (Y:ℝ→ℂ):ℂ:=
  1-2*(1-(gamma a:ℂ))*Y 1-2*(gamma a:ℂ)*(∫u in (0:ℝ)..1,Y u)

lemma photon_frequency_bracket_joint_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated] {a:ℝ} (ha:0≤a) (hot:a<3)
    {K:ι→ℝ} {s:ι→ℂ}
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0)) (S:∀ᶠ i in l,s i∈closedRight):
    Tendsto (fun i=>photonFrequencyBracket a (photonUnit a (K i) ha hot (s i))) l
      (𝓝 (-(opticalIncoherentResidue a))):=by
  have H:=photonUnit_joint_limit ha hot KL SL S (show (1:ℝ)∈Icc 0 1 by norm_num)
  have M:=ordinaryOptical_joint_moment_limit ha hot KL SL S
  have T:Tendsto (fun i=>photonFrequencyBracket a (photonUnit a (K i) ha hot (s i))) l
      (𝓝 (1-2*(1-(gamma a:ℂ))*staticX a 1-2*(gamma a:ℂ)*(∫u in (0:ℝ)..1,staticX a u))):=
    ((tendsto_const_nhds (x:=(1:ℂ))).sub (H.const_mul (2*(1-(gamma a:ℂ))))).sub
      (M.const_mul (2*(gamma a:ℂ)))
  rw [optical_frequency_coeff a] at T
  exact T

theorem actual_hot_photon_momentum_identity {a K:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    {s:ℂ} (S:s∈closedRight):
    let Y:=photonUnit a K ha hot s
    FiniteKStability.greenCurve a K (rootM a K) ha hot s+(gamma a:ℂ)=
      s*photonFrequencyBracket a Y-(K:ℂ)*weightedOpticalMoment a 0 Y+
        (rootM a K:ℂ)*weightedOpticalMoment a 1 Y:=by
  let Y:=unitField (K:=K) (c:=rootM a K) ha hot S
  let D:=unitSlope (K:=K) (c:=rootM a K) ha hot S
  obtain ⟨A,Y0,_⟩:=FiniteKStability.unit_spec ha hot K0 (roots ha K0.le).2 S
  have W:=actual_photon_momentum_Wronskian ha A Y0
  have E:photonUnit a K ha hot s=Y:=photonUnit_eq_actual ha hot S
  have G:FiniteKStability.greenCurve a K (rootM a K) ha hot s=canonical s Y D:=
    actual_green ha hot K0 (roots ha K0.le).2 S
  dsimp only
  rw [E,G]
  exact W

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
