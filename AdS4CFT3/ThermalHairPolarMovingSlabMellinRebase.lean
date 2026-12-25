import AdS4CFT3.ThermalHairPolarMovingSlabIsometricRebase
import AdS4CFT3.ThermalHairPolarMellinJointExponentContinuity

/-! # Exact translation of the true regular Mellin inverse

The weighted radial averaging kernel depends only on
moving distance; its complex exponent, factor of the
moving interval and continuous forcing are not rescaled.
Conjugating the genuine absolute-radius Mellin inverse by
translation gives precisely the fixed-distance Mellin
inverse, not a new candidate operator. This lets genuine
variable backgrounds be compared on one Banach space.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex MeasureTheory
open scoped Interval Topology

def movingSlabPullbackLinear (R a:ℝ):SlabPath R (R+a)→L[ℂ]SlabPath 0 a:=
  (show SlabPath R (R+a)→ₗ[ℂ]SlabPath 0 a from
    { toFun:=movingSlabPullback R a
      map_add':=by intro p q;ext t;rfl
      map_smul':=by intro c p;ext t;rfl }).mkContinuous 1 (by
    intro p;change ‖movingSlabPullback R a p‖≤1*‖p‖;rw [movingSlabPullback_norm,one_mul])

def movingSlabPushforwardLinear (R a:ℝ):SlabPath 0 a→L[ℂ]SlabPath R (R+a):=
  (show SlabPath 0 a→ₗ[ℂ]SlabPath R (R+a) from
    { toFun:=movingSlabPushforward R a
      map_add':=by intro p q;ext t;rfl
      map_smul':=by intro c p;ext t;rfl }).mkContinuous 1 (by
    intro p;change ‖movingSlabPushforward R a p‖≤1*‖p‖;rw [one_mul,←movingSlabPullback_norm R a (movingSlabPushforward R a p),
      movingSlabPullback_pushforward])

theorem movingSlabMellin_ray (R a:ℝ) (ap:0≤a) (f:SlabPath R (R+a))
    (x:Icc (0:ℝ) a) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ray (show R≤R+a by linarith) f (R+x.val) t=
      ray ap (movingSlabPullback R a f) x t:=by
  have xt0:0≤x.val*t:=mul_nonneg x.property.1 ht.1
  have xta:x.val*t≤a:=(mul_le_of_le_one_right x.property.1 ht.2).trans x.property.2
  have e:R+(R+x.val-R)*t=R+x.val*t:=by ring
  unfold ray
  rw [e,zero_add,sub_zero,extend_at f (show R+x.val*t∈Icc R (R+a) from ⟨by linarith,by linarith⟩),
    extend_at (movingSlabPullback R a f) (show x.val*t∈Icc 0 a from ⟨xt0,xta⟩)]
  congr 1

theorem movingSlabMellin_rebase (R a:ℝ) (ap:0<a) (c:ℂ) (cp:0<c.re)
    (f:SlabPath R (R+a)):
    movingSlabPullback R a (mellinInverse (show R≤R+a by linarith) c cp f)=
    mellinInverse ap.le c cp (movingSlabPullback R a f):=by
  ext x
  change mellinRaw _ c f (R+x.val)=mellinRaw _ c _ x
  unfold mellinRaw
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num:(0:ℝ)≤1)] at ht
  exact congrArg (fun y=>(t:ℂ)^(c-1)*y) (movingSlabMellin_ray R a ap.le f x ht)

def rebaseSlabOperator (R a:ℝ) (U:Op (SlabPath R (R+a))):Op (SlabPath 0 a):=
  (movingSlabPullbackLinear R a).comp (U.comp (movingSlabPushforwardLinear R a))

theorem rebaseSlabOperator_mellin (R a:ℝ) (ap:0<a) (c:ℂ) (cp:0<c.re):
    rebaseSlabOperator R a (mellinInverse (show R≤R+a by linarith) c cp)=mellinInverse ap.le c cp:=by
  ext f
  change movingSlabPullback R a (mellinInverse _ c cp (movingSlabPushforward R a f)) _=_
  rw [movingSlabMellin_rebase R a ap c cp,movingSlabPullback_pushforward]

theorem rebaseSlabOperator_norm (R a:ℝ) (U:Op (SlabPath R (R+a))):
    ‖rebaseSlabOperator R a U‖=‖U‖:=by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    change ‖movingSlabPullback R a (U (movingSlabPushforward R a f))‖≤_
    rw [movingSlabPullback_norm]
    have n:‖movingSlabPushforward R a f‖=‖f‖:=by
      rw [←movingSlabPullback_norm R a (movingSlabPushforward R a f),movingSlabPullback_pushforward]
    exact (U.le_opNorm _).trans_eq (by rw [n])
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    have H:‖rebaseSlabOperator R a U (movingSlabPullback R a f)‖≤‖rebaseSlabOperator R a U‖*‖movingSlabPullback R a f‖:=(rebaseSlabOperator R a U).le_opNorm _
    change ‖movingSlabPullback R a (U (movingSlabPushforward R a (movingSlabPullback R a f)))‖≤_ at H
    rwa [movingSlabPushforward_pullback,movingSlabPullback_norm,movingSlabPullback_norm] at H

#print axioms rebaseSlabOperator_mellin
#print axioms rebaseSlabOperator_norm
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
