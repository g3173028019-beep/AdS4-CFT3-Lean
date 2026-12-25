import AdS4CFT3.ThermalHairHomogeneousJointTipSpeedSecant
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingAngularForceJoint

/-! # Genuine joint normalized speed and density slope at the moving tip

The common positive indicial rate is not assumed to
vary continuously with the background. The true speed
derivative follows from the actual denominator flux
slope g and speed, and the ratio S/t inherits its joint
limit 2 by the regular common-zero secant theorem. The
true lapse density is γrp² and the ordinary scalar
gradient and second derivative have already been derived.
These are the actual coefficients entering the Mellin
normal inverse and the physical horizon seed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular
open scoped Topology

def movingOriginalSpeed (R:ℝ→ℝ) (m χ:QBFArealChart→ℝ) (s t:ℝ):ℝ:=
  legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s) (R s+t)

structure MovingOriginalTipCoefficientLimits (R:ℝ→ℝ) (b:ℝ) (m χ φ:QBFArealChart→ℝ):Prop where
  speedRatio : Tendsto (fun w:ℝ×ℝ=>movingOriginalSpeed R m χ w.1 w.2/w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 2)
  speedPrime : Tendsto (fun w:ℝ×ℝ=>deriv (legacyArealSpeed (qBFMetricLapse χ w.1) (qBFMetricBlack m w.1)) (R w.1+w.2))
    (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 2)
  density : Tendsto (fun w:ℝ×ℝ=>deriv (qBFMetricLapse χ w.1) (R w.1+w.2)/qBFMetricLapse χ w.1 (R w.1+w.2))
    (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0)
  gradient : Tendsto (fun w:ℝ×ℝ=>deriv (qBFFamilySlice φ w.1) (R w.1+w.2)) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0)
  gradPrime : Tendsto (fun w:ℝ×ℝ=>deriv (deriv (qBFFamilySlice φ w.1)) (R w.1+w.2)) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 0)

theorem original_quartic_joint_tip_speed_coefficients
    {R δ:ℝ→ℝ} {b γ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ):
    MovingOriginalTipCoefficientLimits R b m χ φ:=by
  let L:Filter (ℝ×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  let r:=fun w:ℝ×ℝ=>R w.1+w.2
  let S:=fun w:ℝ×ℝ=>movingOriginalSpeed R m χ w.1 w.2
  have fr:Tendsto (Prod.fst:ℝ×ℝ→ℝ) L (𝓝 b):=tendsto_fst
  have R1:=Rc.tendsto.comp fr
  rw [Rb] at R1
  have T:Tendsto r L (𝓝 1):=by
    simpa only [r,Function.comp_apply,add_zero] using R1.add
      (tendsto_snd.mono_right nhdsWithin_le_nhds:Tendsto (Prod.snd:ℝ×ℝ→ℝ) L (𝓝 0))
  have rp:∀ᶠ w in L,0<r w:=T.eventually (Ioi_mem_nhds zero_lt_one)
  have tp:∀ᶠ w in L,0<w.2:=tendsto_snd.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>](0:ℝ))
  have C:=original_quartic_moving_tip_coordinate_limit (lam:=1) (μ:=1) gp Rc Rb D E
  let x:=movingZeroAngleCoordinates (movingLegacyQuartic R γ 1 1 h m χ φ)
  have f0:Tendsto (fun w=>x w 1) L (𝓝 0):=by
    simpa [x,baldFiniteCoordinates] using (tendsto_pi_nhds.mp C) 1
  have s0:Tendsto S L (𝓝 0):=by
    apply (show Tendsto (fun w=>r w^2*x w 1) L (𝓝 0) by simpa using (T.pow 2).mul f0).congr'
    filter_upwards [rp] with w hw
    change r w^2*(S w/(r w)^2)=S w
    field_simp [hw.ne']
  have J:=original_quartic_actual_joint_tip_flux_limits gp Rc Rb D E
  let G:=fun w:ℝ×ℝ=>movingTipFluxG R γ h m χ φ w.1 w.2
  have SP:Tendsto (fun w=>G w/(r w)^2-2*S w/r w) L (𝓝 2):=by
    have G0:Tendsto G L (𝓝 2):=J.g
    simpa [Pi.div_def] using (G0.div (T.pow 2) (by norm_num:(1:ℝ)^2≠0)).sub ((s0.const_mul 2).div T one_ne_zero)
  let Sd:=fun s t=>deriv (legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s)) (R s+t)
  have S1:Tendsto (fun w:ℝ×ℝ=>Sd w.1 w.2) L (𝓝 2):=by
    apply SP.congr'
    filter_upwards [fr.eventually E,tp] with w E0 ht
    have hr:R w.1<R w.1+w.2:=by linarith
    have rp:=E0.onShell.radius.trans hr
    have K:=(legacy_areal_speed_radial_jet E0.onShell hr).deriv
    change G w/(r w)^2-2*S w/r w=deriv (legacyArealSpeed (qBFMetricLapse χ w.1) (qBFMetricBlack m w.1)) (R w.1+w.2)
    rw [K]
    dsimp [G,S,r,movingTipFluxG,movingOriginalSpeed,tipFluxG]
    field_simp [rp.ne'] <;> ring
  let A:=fun s=>zeroTipFlux (movingOriginalSpeed R m χ s)
  have E1:∀ᶠ s in 𝓝 b,ContinuousOn (A s) (Icc 0 1)∧A s 0=0∧
      ∀t∈Ioo (0:ℝ) 1,HasDerivAt (A s) (Sd s t) t:=by
    filter_upwards [E,Ends] with s E0 End
    have J(t:ℝ)(ht:0<t):HasDerivAt (movingOriginalSpeed R m χ s) (Sd s t) t:=by
      have e:R s<R s+t:=by linarith
      have H:=((legacy_areal_speed_radial_jet E0.onShell e).differentiableAt.hasDerivAt).comp t ((hasDerivAt_id' t).const_add (R s))
      unfold movingOriginalSpeed Sd
      simpa only [Function.comp_def,mul_one] using H
    have S0:=End.speedZero.comp (tip_distance_radial_tendsto (R s))
    refine ⟨zeroTipFlux_continuousOn (show Tendsto (movingOriginalSpeed R m χ s) (𝓝[>](0:ℝ)) (𝓝 0) from S0)
      (fun t ht=>(J t ht).continuousAt),by simp [A,zeroTipFlux],?_⟩
    intro t ht
    exact zeroTipFlux_hasDerivAt ht.1 (J t ht.1)
  have Ratio:=joint_tip_secant_rate zero_lt_one E1 S1
  have Ratio0:Tendsto (fun w=>S w/w.2) L (𝓝 2):=by
    apply Ratio.congr'
    filter_upwards [tp] with w ht
    simp [A,zeroTipFlux,ht.ne',S]
  have pl:=original_quartic_moving_tip_gradient_joint_zero Rc Rb D E
  have pl1:=original_quartic_moving_flux_derivative_joint_zero gp Rc Rb D E Ends
  have dens:Tendsto (fun w:ℝ×ℝ=>deriv (qBFMetricLapse χ w.1) (r w)/qBFMetricLapse χ w.1 (r w)) L (𝓝 0):=by
    apply (show Tendsto (fun w=>γ*r w*(deriv (qBFFamilySlice φ w.1) (r w))^2) L (𝓝 0) by
      simpa [r] using (T.const_mul γ).mul (pl.pow 2)).congr'
    filter_upwards [fr.eventually E,tp] with w E0 ht
    have hr:R w.1<r w:=by dsimp [r];linarith
    have K:=(E0.onShell.background.lapse _ hr).deriv
    rw [K]
    exact (mul_div_cancel_right₀ _ (show qBFMetricLapse χ w.1 (r w)≠0 from (Real.exp_pos _).ne')).symm
  exact ⟨Ratio0,S1,dens,pl,pl1⟩

#print axioms original_quartic_joint_tip_speed_coefficients
end AdS4CFT3.Scalar.Thermal.Homogeneous

