import AdS4CFT3.ThermalHairPolarMovingHorizonTwoNormalInverses
import AdS4CFT3.ThermalHairPolarMovingHorizonMatrixContraction
import AdS4CFT3.ThermalHairPolarJointHorizonUpdateContinuity

/-! # True normalized incoming seed continuity on a common moving physical slab

The original SeedODE, its original KG/shift inverses,
actual Schur unit and strict reference contraction give
joint continuity of the true three incoming normal paths.
The true prescribed slow area and scalar constants,
constraint-metric slot and all six original advanced
fields follow by the exact physical primitive/Schur
reconstruction. This works at the static frequency and
on the closed causal domain without dividing by z.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a:ℝ}

theorem moving_horizon_rebased_schur_nonzero {R a:ℝ} (H:SlabChart R (R+a)) (γ lam z:ℂ)
    (n:IsUnit (schur H.toChart γ lam z)) (t:Icc (0:ℝ) a):
    schur (rebaseMatterChart R a H).toChart γ lam z t≠0:=by
  have U:IsUnit (movingSlabPullback R a (schur H.toChart γ lam z)):=n.map (movingSlabPullbackRingHom R a)
  rw [movingSlab_pullback_schur] at U
  intro h
  have N:=congrArg (fun q:SlabPath 0 a=>q t) (Ring.mul_inverse_cancel _ U)
  change schur (rebaseMatterChart R a H).toChart γ lam z t*Ring.inverse (schur (rebaseMatterChart R a H).toChart γ lam z) t=1 at N
  rw [h,zero_mul] at N
  exact zero_ne_one N

theorem moving_actual_incoming_normals_joint_continuity
    (R k:X→ℝ) (d s:X→ℝ→ℝ) (G:∀x,HorizonMetric (R x) (R x+a) (k x) (d x) (s x))
    (P:MovingMetricPathContinuity R k d s G x0) (ap:0<a)
    (H:∀x,SlabChart (R x) (R x+a)) (B:JointMatterChartContinuity (fun x=>rebaseMatterChart (R x) a (H x)) x0)
    (γ lam z:X→ℂ) (Γ:ContinuousAt γ x0) (A:ContinuousAt lam x0) (Z:ContinuousAt z x0) (causal:∀x,0≤(z x).re)
    (kg:‖((G x0).kg (z x0)).variation‖<((G x0).kg (z x0)).index.re/2)
    (shift:‖((G x0).longitudinal (z x0)).variation‖<((G x0).longitudinal (z x0)).index.re/2)
    (n:∀ᶠ x in 𝓝 x0,IsUnit (schur (H x).toChart (γ x) (lam x) (z x)))
    (C V:ℂ) (seed:∀x,Seed (R x) (R x+a))
    (row:∀ᶠ x in 𝓝 x0,SeedODE (G x).interval (H x) (d x) (s x) (k x) (γ x) (lam x) (z x) C V (seed x))
    (small:‖horizonOperator (H x0) (integralOp (G x0).interval.le)
      (fun _=>perturbedMellin ((G x0).kg (z x0)) ((G x0).indices_admissible (causal x0)).1)
      (fun _=>perturbedMellin ((G x0).longitudinal (z x0)) ((G x0).indices_admissible (causal x0)).2)
      (γ x0) (lam x0) (z x0)‖<1):
    ContinuousAt (fun x=>movingSeedNormals (R x) a (seed x)) x0:=by
  let U:=fun x=>perturbedMellin ((G x).kg (z x)) ((G x).indices_admissible (causal x)).1
  let Y:=fun x=>perturbedMellin ((G x).longitudinal (z x)) ((G x).indices_admissible (causal x)).2
  let Ur:=fun x=>rebaseSlabOperator (R x) a (U x)
  let Yr:=fun x=>rebaseSlabOperator (R x) a (Y x)
  let J:=fun x=>rebaseMatterChart (R x) a (H x)
  have UC:=actual_moving_KG_normal_inverse_continuity R k d s z G P ap Z causal kg
  have YC:=actual_moving_shift_normal_inverse_continuity R k d s z G P ap Z causal shift
  have n0:=n.self_of_nhds
  have nz:∀t,schur (J x0).toChart (γ x0) (lam x0) (z x0) t≠0:=moving_horizon_rebased_schur_nonzero (H x0) _ _ _ n0
  have sm:‖horizonOperator (J x0) (integralOp ap.le) (fun _=>Ur x0) (fun _=>Yr x0) (γ x0) (lam x0) (z x0)‖<1:=
    (moving_horizon_contraction_bound ap.le (H x0) (U x0) (Y x0) (γ x0) (lam x0) (z x0) n0).trans_lt small
  apply joint_true_horizon_seed_continuity J B γ lam z Γ A Z nz (integralOp ap.le) Ur Yr UC.1 YC.1 C V sm
  filter_upwards [row,UC.2,YC.2,n] with x h u y n'
  intro i
  exact actual_moving_seed_normal_update ap h u y n' i

#print axioms moving_actual_incoming_normals_joint_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
