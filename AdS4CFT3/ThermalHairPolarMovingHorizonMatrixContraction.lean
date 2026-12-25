import AdS4CFT3.ThermalHairPolarMovingSeedRowRebase

/-! # Transfer the actual reference horizon contraction under exact translation

The three normal fields carry the product sup norm.
The true coupled operator on one absolute slab and its
moving-distance form are exactly conjugate under the
component-wise translation isometry. In particular the
strict contraction obtained for the original reference
horizon survives with the same operator bound, rather
than being postulated anew in a varying-background proof.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {R a:ℝ}

def movingThreePullback (R a:ℝ) (q:Three (Domain R (R+a))):Three (Domain 0 a):=
  fun i=>movingSlabPullback R a (q i)

def movingThreePushforward (R a:ℝ) (q:Three (Domain 0 a)):Three (Domain R (R+a)):=
  fun i=>movingSlabPushforward R a (q i)

theorem movingThree_norm (q:Three (Domain R (R+a))):
    ‖movingThreePullback R a q‖=‖q‖:=by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr
    intro i
    change ‖movingSlabPullback R a (q i)‖≤‖q‖
    rw [movingSlabPullback_norm]
    exact norm_le_pi_norm q i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have H:=norm_le_pi_norm (movingThreePullback R a q) i
    change ‖movingSlabPullback R a (q i)‖≤_ at H
    rwa [movingSlabPullback_norm] at H

theorem movingThree_inverse (q:Three (Domain 0 a)):
    movingThreePullback R a (movingThreePushforward R a q)=q:=by
  funext i;exact movingSlabPullback_pushforward R a (q i)

theorem movingThree_push_norm (q:Three (Domain 0 a)):
    ‖movingThreePushforward R a q‖=‖q‖:=by
  rw [←movingThree_norm (movingThreePushforward R a q),movingThree_inverse]

theorem physicalLoads_zero {X:Type*} [TopologicalSpace X] [CompactSpace X] (H:MatterChart X)
    (γ lam z:ℂ) (i:Fin 3):physicalLoads H γ lam z (imposed 0 0) i=0:=by
  have J:imposed (X:=X) 0 0=0:=by funext j;fin_cases j <;> rfl
  rw [J]
  fin_cases i <;> simp [physicalLoads,metricSlot,areaSlot,metricForce,areaForce,half]

theorem moving_horizon_operator_conjugacy (ap:0≤a) (H:SlabChart R (R+a))
    (U Y:Op (SlabPath R (R+a))) (γ lam z:ℂ) (n:IsUnit (schur H.toChart γ lam z))
    (q:Three (Domain R (R+a))):
    movingThreePullback R a (horizonOperator H (integralOp (show R≤R+a by linarith)) (fun _=>U) (fun _=>Y) γ lam z q)=
    horizonOperator (rebaseMatterChart R a H) (integralOp ap) (fun _=>rebaseSlabOperator R a U)
      (fun _=>rebaseSlabOperator R a Y) γ lam z (movingThreePullback R a q):=by
  funext i
  have h:=affine_true_update H (integralOp (show R≤R+a by linarith)) (fun _=>U) (fun _=>Y) γ lam 0 0 z q i
  have h0:horizonForce H (fun _=>U) (fun _=>Y) γ lam 0 0 z i=0:=by
    unfold horizonForce;rw [physicalLoads_zero,map_zero]
  rw [h0,zero_add] at h
  have F:=congrArg (movingSlabPullback R a) h
  rw [movingSlab_rebase_normalOp,movingSlab_pullback_physicalLoads _ _ _ _ n] at F
  have J:(fun j=>movingSlabPullback R a (chartFields (integralOp (show R≤R+a by linarith)) 0 0 q j))=
      chartFields (integralOp ap) 0 0 (movingThreePullback R a q):=by funext j;exact movingSlab_rebase_chartFields ap 0 0 q j
  rw [J] at F
  have G:=affine_true_update (rebaseMatterChart R a H) (integralOp ap) (fun _=>rebaseSlabOperator R a U)
    (fun _=>rebaseSlabOperator R a Y) γ lam 0 0 z (movingThreePullback R a q) i
  have G0:horizonForce (rebaseMatterChart R a H) (fun _=>rebaseSlabOperator R a U) (fun _=>rebaseSlabOperator R a Y)
      γ lam 0 0 z i=0:=by unfold horizonForce;rw [physicalLoads_zero,map_zero]
  rw [G0,zero_add] at G
  exact F.trans G.symm

theorem moving_horizon_contraction_bound (ap:0≤a) (H:SlabChart R (R+a))
    (U Y:Op (SlabPath R (R+a))) (γ lam z:ℂ) (n:IsUnit (schur H.toChart γ lam z)):
    ‖horizonOperator (rebaseMatterChart R a H) (integralOp ap) (fun _=>rebaseSlabOperator R a U)
      (fun _=>rebaseSlabOperator R a Y) γ lam z‖≤
    ‖horizonOperator H (integralOp (show R≤R+a by linarith)) (fun _=>U) (fun _=>Y) γ lam z‖:=by
  let A:=horizonOperator H (integralOp (show R≤R+a by linarith)) (fun _=>U) (fun _=>Y) γ lam z
  let B:=horizonOperator (rebaseMatterChart R a H) (integralOp ap) (fun _=>rebaseSlabOperator R a U) (fun _=>rebaseSlabOperator R a Y) γ lam z
  apply B.opNorm_le_bound (norm_nonneg A)
  intro q
  let p:=movingThreePushforward R a q
  have J:B q=movingThreePullback R a (A p):=by
    have F:=moving_horizon_operator_conjugacy ap H U Y γ lam z n p
    rw [show movingThreePullback R a p=q from movingThree_inverse q] at F
    exact F.symm
  rw [J,movingThree_norm]
  exact (A.le_opNorm p).trans_eq (by rw [show ‖p‖=‖q‖ from movingThree_push_norm q])

theorem moving_horizon_contraction_norm (ap:0≤a) (H:SlabChart R (R+a))
    (U Y:Op (SlabPath R (R+a))) (γ lam z:ℂ) (n:IsUnit (schur H.toChart γ lam z)):
    ‖horizonOperator (rebaseMatterChart R a H) (integralOp ap) (fun _=>rebaseSlabOperator R a U)
      (fun _=>rebaseSlabOperator R a Y) γ lam z‖=
    ‖horizonOperator H (integralOp (show R≤R+a by linarith)) (fun _=>U) (fun _=>Y) γ lam z‖:=by
  apply le_antisymm (moving_horizon_contraction_bound ap H U Y γ lam z n)
  let A:=horizonOperator H (integralOp (show R≤R+a by linarith)) (fun _=>U) (fun _=>Y) γ lam z
  let B:=horizonOperator (rebaseMatterChart R a H) (integralOp ap) (fun _=>rebaseSlabOperator R a U) (fun _=>rebaseSlabOperator R a Y) γ lam z
  apply A.opNorm_le_bound (norm_nonneg B)
  intro q
  have J:=moving_horizon_operator_conjugacy ap H U Y γ lam z n q
  have K:=B.le_opNorm (movingThreePullback R a q)
  change ‖B (movingThreePullback R a q)‖≤‖B‖*‖movingThreePullback R a q‖ at K
  rw [←J,movingThree_norm,movingThree_norm] at K
  exact K

#print axioms moving_horizon_contraction_norm
#print axioms moving_horizon_contraction_bound
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
