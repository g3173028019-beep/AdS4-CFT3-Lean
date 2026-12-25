import AdS4CFT3.ThermalHairPolarMellinBackreaction
import AdS4CFT3.ThermalHairPolarMovingHorizonReductionContinuity
import AdS4CFT3.ThermalHairPolarJointPhysicalHorizonColumns

/-! # Rebase of the true canonical coupled horizon chart

Every old chart coefficient is transported to a common
physical moving-distance slab. We retain the original
Einstein/KG lapse, speed, Schur redshift and metric-normal
mixing, so the subsequent joint operator argument uses
exactly the old physical equations, rather than a frozen
background approximation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a:ℝ}

def rebaseMatterChart (R a:ℝ) (H:SlabChart R (R+a)):MatterChart (Icc (0:ℝ) a) where
  radius:=movingSlabPullback R a H.radius
  invRadius:=movingSlabPullback R a H.invRadius
  lapse:=movingSlabPullback R a H.lapse
  speed:=movingSlabPullback R a H.speed
  redshift:=movingSlabPullback R a H.redshift
  profile:=movingSlabPullback R a H.profile
  potentialSlope:=movingSlabPullback R a H.potentialSlope
  mass:=movingSlabPullback R a H.mass
  metricMix:=movingSlabPullback R a H.metricMix

theorem movingSlab_radius_continuous (R:X→ℝ) (C:ContinuousAt R x0):
    ContinuousAt (fun x=>movingSlabPullback (R x) a (realRadius (R x) (R x+a))) x0:=by
  apply joint_compact_profile_norm_continuity
  intro t
  change ContinuousAt (fun w:X×Icc (0:ℝ) a=>((R w.1+w.2.val:ℝ):ℂ)) (x0,t)
  exact Complex.continuous_ofReal.continuousAt.comp ((C.comp continuous_fst.continuousAt).add (continuous_subtypeVal.continuousAt.comp continuous_snd.continuousAt))

structure MovingMatterPathContinuity (R:X→ℝ) (L P Q B M:∀x,SlabPath (R x) (R x+a)) (x0:X):Prop where
  lapse : ContinuousAt (fun x=>movingSlabPullback (R x) a (L x)) x0
  profile : ContinuousAt (fun x=>movingSlabPullback (R x) a (P x)) x0
  profilePrime : ContinuousAt (fun x=>movingSlabPullback (R x) a (Q x)) x0
  potentialSlope : ContinuousAt (fun x=>movingSlabPullback (R x) a (B x)) x0
  mass : ContinuousAt (fun x=>movingSlabPullback (R x) a (M x)) x0

set_option maxHeartbeats 600000 in
theorem moving_actual_canonical_slab_joint_continuity
    (R k d₀ p₀ p₁ l B₀ U₀:X→ℝ) (d s p pot mass:X→ℝ→ℝ)
    (H:∀x,HorizonLimits (R x) (k x) (d₀ x) (p₀ x) (p₁ x) (l x) (B₀ x) (U₀ x) (d x) (s x) (p x) (pot x) (mass x))
    (G:∀x,HorizonMetric (R x) (R x+a) (k x) (d x) (s x))
    (M:MovingMetricPathContinuity R k d s G x0)
    (B:MovingMatterPathContinuity (a:=a) R
      (fun x=>realClosed (d x) (H x).lapseTip (H x).lapseCont)
      (fun x=>realClosed (p x) (H x).scalarTip (H x).profileCont)
      (fun x=>realClosed (deriv (p x)) (H x).scalarNormal (H x).secondCont)
      (fun x=>realClosed (pot x) (H x).potentialTip (H x).slopeCont)
      (fun x=>realClosed (mass x) (H x).massTip (H x).massCont) x0):
    JointMatterChartContinuity (fun x=>rebaseMatterChart (R x) a (canonicalSlab (H x) (G x))) x0:=by
  let r:=fun x=>movingSlabPullback (R x) a (realRadius (R x) (R x+a))
  have r0:ContinuousAt r x0:=movingSlab_radius_continuous R M.radius
  refine ⟨r0,movingSlab_inverse_radius_continuous R (fun x=>(H x).radius) M.radius,B.lapse,M.speed,?_,B.profile,B.potentialSlope,B.mass,?_⟩
  · simp only [rebaseMatterChart,canonicalSlab,movingSlab_pullback_add,movingSlab_pullback_mul]
    exact M.speedPrime.add (M.speed.mul M.densitySlope)
  · simp only [rebaseMatterChart,canonicalSlab,movingSlab_pullback_add,movingSlab_pullback_sub,
      movingSlab_pullback_mul,movingSlab_pullback_pow]
    have r2:ContinuousAt (fun x=>r x^2) x0:=r0.pow 2
    have rp:=r2.mul B.profile
    have rpp:=r2.mul B.profilePrime
    have r2p:ContinuousAt (fun x=>2*r x*movingSlabPullback (R x) a (realClosed (p x) (H x).scalarTip (H x).profileCont)) x0:=
      ((continuousAt_const.mul r0).mul B.profile)
    exact ((rp.mul M.densitySlope).sub rpp).sub r2p

#print axioms moving_actual_canonical_slab_joint_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
