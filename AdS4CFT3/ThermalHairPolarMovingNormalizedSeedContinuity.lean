import AdS4CFT3.ThermalHairPolarMovingNormalizedSeedNormals

/-! Exact reconstruction of all six actual advanced fields from the jointly continuous original normalized normals. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a:ℝ}

def movingSeedComponents (R a:ℝ) (P:Seed R (R+a)):Fin 6→SlabPath 0 a:=
  ![movingSlabPullback R a P.area,movingSlabPullback R a P.scalar,movingSlabPullback R a P.metric,
    movingSlabPullback R a P.areaNormal,movingSlabPullback R a P.scalarNormal,movingSlabPullback R a P.shift]

theorem movingSeedComponents_joint_continuity
    (R k:X→ℝ) (d s:X→ℝ→ℝ) (H:∀x,SlabChart (R x) (R x+a))
    (B:JointMatterChartContinuity (fun x=>rebaseMatterChart (R x) a (H x)) x0) (ap:0<a)
    (γ lam z:X→ℂ) (Γ:ContinuousAt γ x0) (A:ContinuousAt lam x0) (Z:ContinuousAt z x0)
    (n:∀ᶠ x in 𝓝 x0,IsUnit (schur (H x).toChart (γ x) (lam x) (z x)))
    (C V:ℂ) (seed:∀x,Seed (R x) (R x+a))
    (row:∀ᶠ x in 𝓝 x0,SeedODE (show R x<R x+a by linarith) (H x) (d x) (s x) (k x) (γ x) (lam x) (z x) C V (seed x))
    (N:ContinuousAt (fun x=>movingSeedNormals (R x) a (seed x)) x0):
    ContinuousAt (fun x=>movingSeedComponents (R x) a (seed x)) x0:=by
  let J:=fun x=>rebaseMatterChart (R x) a (H x)
  let q:=fun x=>movingSeedNormals (R x) a (seed x)
  have q0(i:Fin 3):ContinuousAt (fun x=>q x i) x0:=(continuous_apply i).continuousAt.comp N
  let u:=fun x=>lift C+integralOp ap.le (q x 0)
  let v:=fun x=>lift V+integralOp ap.le (q x 1)
  have U:ContinuousAt u x0:=continuousAt_const.add ((integralOp ap.le).continuous.continuousAt.comp (q0 0))
  have V0:ContinuousAt v x0:=continuousAt_const.add ((integralOp ap.le).continuous.continuousAt.comp (q0 1))
  have nz:∀t,schur (J x0).toChart (γ x0) (lam x0) (z x0) t≠0:=moving_horizon_rebased_schur_nonzero (H x0) _ _ _ n.self_of_nhds
  have E0:∀ᶠ x in 𝓝 x0,movingSlabPullback (R x) a (seed x).area=u x:=by
    filter_upwards [row] with x R0
    have pr:=unique_primitive (rb:=show R x<R x+a by linarith) R0.areaPrimitive (total_primitive_is_solution (show R x≤R x+a by linarith) C (seed x).areaNormal)
    rw [pr]
    change movingSlabPullback (R x) a (lift C+integralOp _ ((seed x).areaNormal))=_
    rw [movingSlab_pullback_add,movingSlab_pullback_lift,movingSlab_primitive_rebase _ _ ap.le]
    rfl
  have E1:∀ᶠ x in 𝓝 x0,movingSlabPullback (R x) a (seed x).scalar=v x:=by
    filter_upwards [row] with x R0
    have pr:=unique_primitive (rb:=show R x<R x+a by linarith) R0.scalarPrimitive (total_primitive_is_solution (show R x≤R x+a by linarith) V (seed x).scalarNormal)
    rw [pr]
    change movingSlabPullback (R x) a (lift V+integralOp _ ((seed x).scalarNormal))=_
    rw [movingSlab_pullback_add,movingSlab_pullback_lift,movingSlab_primitive_rebase _ _ ap.le]
    rfl
  have AreaC:ContinuousAt (fun x=>movingSlabPullback (R x) a (seed x).area) x0:=U.congr_of_eventuallyEq E0
  have ScalarC:ContinuousAt (fun x=>movingSlabPullback (R x) a (seed x).scalar) x0:=V0.congr_of_eventuallyEq E1
  have MC:=joint_horizon_geometric_slots_continuity J B γ lam z Γ A Z nz u v (fun x=>q x 2) (fun x=>q x 1) U V0 (q0 2) (q0 1)
  have E2:∀ᶠ x in 𝓝 x0,movingSlabPullback (R x) a (seed x).metric=metricSlot (J x).toChart (γ x) (lam x) (z x) (u x) (v x) (q x 2) (q x 1):=by
    filter_upwards [row,n,E0,E1] with x R0 N0 h0 h1
    have T:=invert_original_chart N0 R0.mixed R0.hamiltonian
    rw [T.1,movingSlab_pullback_metricSlot _ _ _ _ N0,h0,h1]
    rfl
  have MetricC:ContinuousAt (fun x=>movingSlabPullback (R x) a (seed x).metric) x0:=MC.1.congr_of_eventuallyEq E2
  apply continuousAt_pi.mpr
  intro i;fin_cases i
  · exact AreaC
  · exact ScalarC
  · exact MetricC
  · exact q0 0
  · exact q0 1
  · exact q0 2

#print axioms movingSeedComponents_joint_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
