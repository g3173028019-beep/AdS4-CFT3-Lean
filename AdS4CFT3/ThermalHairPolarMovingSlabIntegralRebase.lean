import AdS4CFT3.ThermalHairPolarMovingSlabMellinRebase
import AdS4CFT3.ThermalHairPolarAnalyticPrimitive

/-! # Exact physical Volterra primitive on the moving-distance slab

The original slow area and scalar variables are reconstructed
by integrating their true radial normal from the actual
moving horizon. Translation gives precisely the ordinary
physical distance primitive, preserving both prescribed
horizon constants and the full radial integration measure.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex MeasureTheory
open scoped Interval Topology

theorem movingSlab_primitive_rebase (R a:ℝ) (ap:0≤a) (f:SlabPath R (R+a)):
    movingSlabPullback R a (integralOp (show R≤R+a by linarith) f)=
      integralOp ap (movingSlabPullback R a f):=by
  ext t
  change (∫r in R..R+t.val,extendPath _ f r)=∫u in (0:ℝ)..t.val,extendPath ap (movingSlabPullback R a f) u
  rw [←show (∫u in (0:ℝ)..t.val,extendPath (show R≤R+a by linarith) f (R+u))=
      ∫r in R..R+t.val,extendPath (show R≤R+a by linarith) f r by simp]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.property.1] at hu
  have e:R+u∈Icc R (R+a):=⟨by linarith [hu.1],by linarith [hu.2,t.property.2]⟩
  have e0:u∈Icc 0 a:=⟨hu.1,hu.2.trans t.property.2⟩
  change extendPath (show R≤R+a by linarith) f (R+u)=extendPath ap (movingSlabPullback R a f) u
  rw [extend_at f e,extend_at (movingSlabPullback R a f) e0]
  rfl

theorem rebaseSlabOperator_integral (R a:ℝ) (ap:0≤a):
    rebaseSlabOperator R a (integralOp (show R≤R+a by linarith))=integralOp ap:=by
  ext f x
  change movingSlabPullback R a (integralOp _ (movingSlabPushforward R a f)) x=_
  rw [movingSlab_primitive_rebase R a ap,movingSlabPullback_pushforward]

#print axioms rebaseSlabOperator_integral
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
