import AdS4CFT3.ThermalHairPolarMovingSlabNormalContinuity
import AdS4CFT3.ThermalHairPolarJointCompactSlabProfiles
import AdS4CFT3.ThermalHairPolarMellinGeometry

/-! # Actual KG and shift normal coefficients on a common moving horizon slab

Only the physical speed S, its derivative, the normalized
lapse slope D'/D and the regular inverse (r-R)/S are
needed. Their translated paths are the original metric
chart, not new freely chosen effective potentials. The
true KG and shift indicial coefficients are respectively
1+2z/k and 2+2z/k, even if the physical horizon itself
moves with the background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a:ℝ}

structure MovingMetricPathContinuity (R k:X→ℝ) (d s:X→ℝ→ℝ)
    (G:∀x,HorizonMetric (R x) (R x+a) (k x) (d x) (s x)) (x0:X):Prop where
  radius : ContinuousAt R x0
  gravity : ContinuousAt k x0
  speed : ContinuousAt (fun x=>movingSlabPullback (R x) a (G x).speed) x0
  speedPrime : ContinuousAt (fun x=>movingSlabPullback (R x) a (G x).speedPrime) x0
  densitySlope : ContinuousAt (fun x=>movingSlabPullback (R x) a (G x).densitySlope) x0
  normalInverse : ContinuousAt (fun x=>movingSlabPullback (R x) a (G x).normalInverse) x0

theorem movingSlab_pullback_add {R a:ℝ} (p q:SlabPath R (R+a)):
    movingSlabPullback R a (p+q)=movingSlabPullback R a p+movingSlabPullback R a q:=by ext t;rfl

theorem movingSlab_pullback_sub {R a:ℝ} (p q:SlabPath R (R+a)):
    movingSlabPullback R a (p-q)=movingSlabPullback R a p-movingSlabPullback R a q:=by ext t;rfl

theorem movingSlab_pullback_mul {R a:ℝ} (p q:SlabPath R (R+a)):
    movingSlabPullback R a (p*q)=movingSlabPullback R a p*movingSlabPullback R a q:=by ext t;rfl

theorem movingSlab_pullback_pow {R a:ℝ} (p:SlabPath R (R+a)) (n:ℕ):
    movingSlabPullback R a (p^n)=movingSlabPullback R a p^n:=by
  ext t
  simp only [ContinuousMap.pow_apply]
  rfl

theorem movingSlab_pullback_lift {R a:ℝ} (c:ℂ):
    movingSlabPullback R a (lift c)=lift c:=by ext t;rfl

theorem movingSlab_lift_continuous : Continuous (fun c:ℂ=>(lift c:SlabPath 0 a)):=by
  rw [continuous_iff_continuousAt]
  intro c
  apply joint_compact_profile_norm_continuity (fun v:ℂ=>(lift v:SlabPath 0 a))
  intro t
  change ContinuousAt (Prod.fst:ℂ×Icc (0:ℝ) a→ℂ) (c,t)
  exact continuous_fst.continuousAt

theorem movingSlab_inverse_radius_continuous (R:X→ℝ) (rp:∀x,0<R x)
    (C:ContinuousAt R x0):
    ContinuousAt (fun x=>movingSlabPullback (R x) a (inverseRadius (rp x) (R x+a))) x0:=by
  apply joint_compact_profile_norm_continuity
  intro t
  change ContinuousAt (fun w:X×Icc (0:ℝ) a=>((R w.1+w.2.val:ℝ):ℂ)⁻¹) (x0,t)
  have H:ContinuousAt (fun w:X×Icc (0:ℝ) a=>R w.1+w.2.val) (x0,t):=
    (C.comp continuous_fst.continuousAt).add (continuous_subtypeVal.continuousAt.comp continuous_snd.continuousAt)
  apply (Complex.continuous_ofReal.continuousAt.comp H).inv₀
  exact Complex.ofReal_ne_zero.mpr (by dsimp;linarith [rp x0,t.property.1])

structure MovingReductionPathContinuity (R:X→ℝ) (z:X→ℂ)
    (N:∀x,NormalData (R x) (R x+a)) (D:∀x,SimpleReduction (N x) (z x)) (x0:X):Prop where
  index : ContinuousAt (fun x=>(D x).index) x0
  scale : ContinuousAt (fun x=>movingSlabPullback (R x) a (D x).scale) x0
  variation : ContinuousAt (fun x=>movingSlabPullback (R x) a (D x).variation) x0

theorem moving_horizon_KG_reduction_continuity
    (R k:X→ℝ) (d s:X→ℝ→ℝ) (z:X→ℂ)
    (G:∀x,HorizonMetric (R x) (R x+a) (k x) (d x) (s x))
    (P:MovingMetricPathContinuity R k d s G x0) (Z:ContinuousAt z x0):
    MovingReductionPathContinuity R z (fun x=>scalarNormal (G x).interval (s x) (k x))
      (fun x=>(G x).kg (z x)) x0:=by
  have K:ContinuousAt (fun x=>(k x:ℂ)) x0:=Complex.continuous_ofReal.continuousAt.comp P.gravity
  have I:ContinuousAt (fun x=>((G x).kg (z x)).index) x0:=by
    simp_rw [fun x=>(G x).spectral_indices (z x) |>.1]
    exact continuousAt_const.add ((continuousAt_const.mul Z).div K (Complex.ofReal_ne_zero.mpr (G x0).kpos.ne'))
  let invR:=fun x=>movingSlabPullback (R x) a (inverseRadius (G x).Rpos (R x+a))
  have IR:ContinuousAt invR x0:=movingSlab_inverse_radius_continuous R (fun x=>(G x).Rpos) P.radius
  have ZP:ContinuousAt (fun x=>(lift (z x):SlabPath 0 a)) x0:=movingSlab_lift_continuous.continuousAt.comp Z
  have IP:ContinuousAt (fun x=>(lift (((G x).kg (z x)).index):SlabPath 0 a)) x0:=movingSlab_lift_continuous.continuousAt.comp I
  refine ⟨I,?_,?_⟩
  · simp only [HorizonMetric.kg,movingSlab_pullback_mul,movingSlab_pullback_pow]
    exact P.normalInverse.mul (IR.pow 2)
  · simp only [SimpleReduction.variation,HorizonMetric.kg,movingSlab_pullback_sub,movingSlab_pullback_mul,
      movingSlab_pullback_add,movingSlab_pullback_lift]
    change ContinuousAt (fun x=>movingSlabPullback (R x) a (G x).normalInverse*
      (2*movingSlabPullback (R x) a (G x).speed*invR x+movingSlabPullback (R x) a (G x).speedPrime+2*lift (z x))-
      lift (((G x).kg (z x)).index)) x0
    exact (P.normalInverse.mul ((((continuousAt_const.mul P.speed).mul IR).add P.speedPrime).add (continuousAt_const.mul ZP))).sub IP

theorem moving_horizon_shift_reduction_continuity
    (R k:X→ℝ) (d s:X→ℝ→ℝ) (z:X→ℂ)
    (G:∀x,HorizonMetric (R x) (R x+a) (k x) (d x) (s x))
    (P:MovingMetricPathContinuity R k d s G x0) (Z:ContinuousAt z x0):
    MovingReductionPathContinuity R z (fun x=>shiftNormal (G x).interval (d x) (s x) (k x))
      (fun x=>(G x).longitudinal (z x)) x0:=by
  have K:ContinuousAt (fun x=>(k x:ℂ)) x0:=Complex.continuous_ofReal.continuousAt.comp P.gravity
  have I:ContinuousAt (fun x=>((G x).longitudinal (z x)).index) x0:=by
    simp_rw [fun x=>(G x).spectral_indices (z x) |>.2]
    exact continuousAt_const.add ((continuousAt_const.mul Z).div K (Complex.ofReal_ne_zero.mpr (G x0).kpos.ne'))
  have ZP:ContinuousAt (fun x=>(lift (z x):SlabPath 0 a)) x0:=movingSlab_lift_continuous.continuousAt.comp Z
  have IP:ContinuousAt (fun x=>(lift (((G x).longitudinal (z x)).index):SlabPath 0 a)) x0:=movingSlab_lift_continuous.continuousAt.comp I
  refine ⟨I,P.normalInverse,?_⟩
  simp only [SimpleReduction.variation,HorizonMetric.longitudinal,movingSlab_pullback_sub,movingSlab_pullback_mul,
    movingSlab_pullback_add,movingSlab_pullback_lift]
  change ContinuousAt (fun x=>movingSlabPullback (R x) a (G x).normalInverse*
    (2*movingSlabPullback (R x) a (G x).speedPrime+movingSlabPullback (R x) a (G x).speed*movingSlabPullback (R x) a (G x).densitySlope+2*lift (z x))-
      lift (((G x).longitudinal (z x)).index)) x0
  exact (P.normalInverse.mul (((continuousAt_const.mul P.speedPrime).add (P.speed.mul P.densitySlope)).add (continuousAt_const.mul ZP))).sub IP

#print axioms moving_horizon_KG_reduction_continuity
#print axioms moving_horizon_shift_reduction_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
