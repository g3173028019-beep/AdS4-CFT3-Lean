import AdS4CFT3.ThermalHairPolarMovingNormalizedSeedContinuity

/-! # Construct the two actual normalized incoming columns on one common slab

The true original coupled operator has a strict reference
contraction. The actual translated operator is continuous
and its norm agrees with the physical absolute operator.
Hence the original selected affine solution exists on
one common moving-distance slab for nearby parameters.
The original physical SeedODE is recovered with both
prescribed advanced constants, and the actual translated
six-field solution is jointly continuous. This supplies
a family of genuine incoming solutions, not an assumed
jointly continuous selection from individual frequency
existence theorems.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X} {a:ℝ}

theorem actual_moving_normalized_seed_construction
    (R k:X→ℝ) (d s:X→ℝ→ℝ) (G:∀x,HorizonMetric (R x) (R x+a) (k x) (d x) (s x))
    (P:MovingMetricPathContinuity R k d s G x0) (ap:0<a)
    (H:∀x,SlabChart (R x) (R x+a)) (B:JointMatterChartContinuity (fun x=>rebaseMatterChart (R x) a (H x)) x0)
    (γ lam z:X→ℂ) (Γ:ContinuousAt γ x0) (A:ContinuousAt lam x0) (Z:ContinuousAt z x0) (causal:∀x,0≤(z x).re)
    (kg:‖((G x0).kg (z x0)).variation‖<((G x0).kg (z x0)).index.re/2)
    (shift:‖((G x0).longitudinal (z x0)).variation‖<((G x0).longitudinal (z x0)).index.re/2)
    (n:∀ᶠ x in 𝓝 x0,IsUnit (schur (H x).toChart (γ x) (lam x) (z x))) (C V:ℂ)
    (small:‖horizonOperator (H x0) (integralOp (G x0).interval.le)
      (fun _=>perturbedMellin ((G x0).kg (z x0)) ((G x0).indices_admissible (causal x0)).1)
      (fun _=>perturbedMellin ((G x0).longitudinal (z x0)) ((G x0).indices_admissible (causal x0)).2)
      (γ x0) (lam x0) (z x0)‖<1):
    ∃seed:∀x,Seed (R x) (R x+a),
      ContinuousAt (fun x=>movingSeedComponents (R x) a (seed x)) x0∧
      ∀ᶠ x in 𝓝 x0,SeedODE (G x).interval (H x) (d x) (s x) (k x) (γ x) (lam x) (z x) C V (seed x)∧
        ∀Q,SeedODE (G x).interval (H x) (d x) (s x) (k x) (γ x) (lam x) (z x) C V Q→Q=seed x:=by
  let U:=fun x=>perturbedMellin ((G x).kg (z x)) ((G x).indices_admissible (causal x)).1
  let Y:=fun x=>perturbedMellin ((G x).longitudinal (z x)) ((G x).indices_admissible (causal x)).2
  let Ur:=fun x=>rebaseSlabOperator (R x) a (U x)
  let Yr:=fun x=>rebaseSlabOperator (R x) a (Y x)
  let J:=fun x=>rebaseMatterChart (R x) a (H x)
  let T:=fun x=>horizonOperator (H x) (integralOp (G x).interval.le) (fun _=>U x) (fun _=>Y x) (γ x) (lam x) (z x)
  let Tr:=fun x=>horizonOperator (J x) (integralOp ap.le) (fun _=>Ur x) (fun _=>Yr x) (γ x) (lam x) (z x)
  let f:=fun x=>horizonForce (H x) (fun _=>U x) (fun _=>Y x) (γ x) (lam x) C V (z x)
  let q:=fun x=>selected (fun _=>T x) (fun _=>f x) 0
  let seed:=fun x=>realizeSeed (G x).interval.le (H x) (γ x) (lam x) C V (z x) (q x)
  have UC:=actual_moving_KG_normal_inverse_continuity R k d s z G P ap Z causal kg
  have YC:=actual_moving_shift_normal_inverse_continuity R k d s z G P ap Z causal shift
  have nz:=moving_horizon_rebased_schur_nonzero (H x0) _ _ _ n.self_of_nhds
  have TC:ContinuousAt Tr x0:=joint_true_horizon_operator_continuity J B γ lam z Γ A Z nz (integralOp ap.le) Ur Yr UC.1 YC.1
  have sm:‖Tr x0‖<1:=(moving_horizon_contraction_bound ap.le (H x0) (U x0) (Y x0) (γ x0) (lam x0) (z x0) n.self_of_nhds).trans_lt small
  have W:∀ᶠ x in 𝓝 x0,IsUnit (1-T x):=by
    filter_upwards [TC.norm.eventually (Iio_mem_nhds sm),n] with x hx hn
    have eq:‖Tr x‖=‖T x‖:=moving_horizon_contraction_norm ap.le (H x) (U x) (Y x) (γ x) (lam x) (z x) hn
    rw [eq] at hx
    exact IsUnit.one_sub_of_norm_lt_one hx
  have rows:∀ᶠ x in 𝓝 x0,SeedODE (G x).interval (H x) (d x) (s x) (k x) (γ x) (lam x) (z x) C V (seed x)∧
        ∀Q,SeedODE (G x).interval (H x) (d x) (s x) (k x) (γ x) (lam x) (z x) C V Q→Q=seed x:=by
    filter_upwards [W,UC.2,YC.2,n] with x hx u y hn
    have fixed:∀i,q x i=normalOp (fun _=>U x) (fun _=>Y x) (z x) i
        (physicalLoads (H x) (γ x) (lam x) (z x) (chartFields (integralOp (G x).interval.le) C V (q x)) i):=fun i=>
      (congrFun (resolves_equation (A:=fun _=>T x) (z:=0) hx (f x)) i).trans
      (affine_true_update (H x) (integralOp (G x).interval.le) (fun _=>U x) (fun _=>Y x) (γ x) (lam x) C V (z x) (q x) i)
    refine ⟨physical_rows_of_update u y hn (q x) fixed,?_⟩
    intro Q QP
    have fQ:seedNormals Q=f x+T x (seedNormals Q):=by
      funext i
      exact (QP.normal_update u y hn i).trans (affine_true_update (H x) (integralOp (G x).interval.le) (fun _=>U x) (fun _=>Y x) (γ x) (lam x) C V (z x) (seedNormals Q) i).symm
    have eq:seedNormals Q=q x:=no_other_fixed (A:=fun _=>T x) (z:=0) hx fQ
    exact (QP.reconstruct hn).trans (congrArg (realizeSeed (G x).interval.le (H x) (γ x) (lam x) C V (z x)) eq)
  have N:=moving_actual_incoming_normals_joint_continuity R k d s G P ap H B γ lam z Γ A Z causal kg shift n C V seed (rows.mono fun _ h=>h.1) small
  have CM:=movingSeedComponents_joint_continuity R k d s H B ap γ lam z Γ A Z n C V seed (rows.mono fun _ h=>h.1) N
  exact ⟨seed,CM,rows⟩

theorem actual_moving_normalized_seed_from_reference
    (R k:X→ℝ) (d s:X→ℝ→ℝ) (G:∀x,HorizonMetric (R x) (R x+a) (k x) (d x) (s x))
    (P:MovingMetricPathContinuity R k d s G x0) (ap:0<a)
    (H:∀x,SlabChart (R x) (R x+a)) (B:JointMatterChartContinuity (fun x=>rebaseMatterChart (R x) a (H x)) x0)
    (γ lam z:X→ℂ) (Γ:ContinuousAt γ x0) (A:ContinuousAt lam x0) (Z:ContinuousAt z x0) (causal:∀x,0≤(z x).re)
    (kg:‖((G x0).kg (z x0)).variation‖<((G x0).kg (z x0)).index.re/2)
    (shift:‖((G x0).longitudinal (z x0)).variation‖<((G x0).longitudinal (z x0)).index.re/2)
    (n0:IsUnit (schur (H x0).toChart (γ x0) (lam x0) (z x0))) (C V:ℂ)
    (small:‖horizonOperator (H x0) (integralOp (G x0).interval.le)
      (fun _=>perturbedMellin ((G x0).kg (z x0)) ((G x0).indices_admissible (causal x0)).1)
      (fun _=>perturbedMellin ((G x0).longitudinal (z x0)) ((G x0).indices_admissible (causal x0)).2)
      (γ x0) (lam x0) (z x0)‖<1):
    ∃seed:∀x,Seed (R x) (R x+a),
      ContinuousAt (fun x=>movingSeedComponents (R x) a (seed x)) x0∧
      ∀ᶠ x in 𝓝 x0,SeedODE (G x).interval (H x) (d x) (s x) (k x) (γ x) (lam x) (z x) C V (seed x)∧
        ∀Q,SeedODE (G x).interval (H x) (d x) (s x) (k x) (γ x) (lam x) (z x) C V Q→Q=seed x:=by
  have nz:=moving_horizon_rebased_schur_nonzero (H x0) _ _ _ n0
  have n:=joint_horizon_schur_unit (fun x=>rebaseMatterChart (R x) a (H x)) B γ lam z Γ A Z nz
  have NU:∀ᶠ x in 𝓝 x0,IsUnit (schur (H x).toChart (γ x) (lam x) (z x)):=n.mono fun x h=>
    (movingSlab_schur_unit_iff (H x) _ _ _).mp h
  exact actual_moving_normalized_seed_construction R k d s G P ap H B γ lam z Γ A Z causal kg shift NU C V small

#print axioms actual_moving_normalized_seed_from_reference
#print axioms actual_moving_normalized_seed_construction
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
