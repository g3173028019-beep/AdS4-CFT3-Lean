import AdS4CFT3.ThermalHairPolarJointPhysicalHorizonColumns
import AdS4CFT3.ThermalHairPolarAnalyticHorizonMatrix
import AdS4CFT3.ThermalHairPolarJointAffineSeedContinuity

/-! # Joint dependence of both normalized true coupled incoming columns

The original three fast-variable horizon update is a
finite sum of exact Schur coefficients, physical Volterra
propagators and KG/shift normal inverses. Once all of
these genuinely vary continuously on the fixed slab,
its operator norm and force are continuous in both
parameters. A single strict reference contraction gives
local continuity of the unique normalized seed, without
postulating any independent continuous incoming family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {X P:Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace P] {b:P}

theorem joint_true_row_operator_continuity (H:P→MatterChart X) (C:JointMatterChartContinuity H b)
    (γ lam z:P→ℂ) (G:ContinuousAt γ b) (A:ContinuousAt lam b) (Z:ContinuousAt z b)
    (n:∀x,schur (H b).toChart (γ b) (lam b) (z b) x≠0) (I:Op (Path X)) (i:Fin 3):
    ContinuousAt (fun p=>rowOperator (H p) I (γ p) (lam p) (z p) i) b:=by
  unfold rowOperator
  have J(j:Fin 4):ContinuousAt (fun p=>(ContinuousLinearMap.mul ℂ (Path X) (geometricColumn (H p) (γ p) (lam p) (z p) i j)).comp (propagateField I j)) b:=by
    have E:=joint_true_horizon_column_continuity H C γ lam z G A Z n i j
    have M:ContinuousAt (fun p=>ContinuousLinearMap.mul ℂ (Path X) (geometricColumn (H p) (γ p) (lam p) (z p) i j)) b:=
      (ContinuousLinearMap.mul ℂ (Path X)).continuous.continuousAt.comp E
    exact M.clm_comp continuousAt_const
  simp_rw [Fin.sum_univ_four]
  exact (((J 0).add (J 1)).add (J 2)).add (J 3)

theorem joint_true_normal_operator_continuity (U Y:P→Op (Path X)) (u:ContinuousAt U b) (y:ContinuousAt Y b)
    (z:P→ℂ) (i:Fin 3):
    ContinuousAt (fun p=>normalOp (fun _=>U p) (fun _=>Y p) (z p) i) b:=by
  fin_cases i
  · exact continuousAt_const
  · exact u
  · exact y

theorem joint_true_horizon_operator_continuity (H:P→MatterChart X) (C:JointMatterChartContinuity H b)
    (γ lam z:P→ℂ) (G:ContinuousAt γ b) (A:ContinuousAt lam b) (Z:ContinuousAt z b)
    (n:∀x,schur (H b).toChart (γ b) (lam b) (z b) x≠0)
    (I:Op (Path X)) (U Y:P→Op (Path X)) (u:ContinuousAt U b) (y:ContinuousAt Y b):
    ContinuousAt (fun p=>horizonOperator (H p) I (fun _=>U p) (fun _=>Y p) (γ p) (lam p) (z p)) b:=by
  unfold horizonOperator
  have J(i:Fin 3):ContinuousAt (fun p=>(insertAt i).comp ((normalOp (fun _=>U p) (fun _=>Y p) (z p) i).comp (rowOperator (H p) I (γ p) (lam p) (z p) i))) b:=
    continuousAt_const.clm_comp ((joint_true_normal_operator_continuity U Y u y z i).clm_comp
      (joint_true_row_operator_continuity H C γ lam z G A Z n I i))
  simp_rw [Fin.sum_univ_three]
  exact ((J 0).add (J 1)).add (J 2)

theorem joint_true_horizon_force_continuity (H:P→MatterChart X) (C:JointMatterChartContinuity H b)
    (γ lam z:P→ℂ) (G:ContinuousAt γ b) (A:ContinuousAt lam b) (Z:ContinuousAt z b)
    (n:∀x,schur (H b).toChart (γ b) (lam b) (z b) x≠0)
    (U Y:P→Op (Path X)) (u:ContinuousAt U b) (y:ContinuousAt Y b) (c v:ℂ):
    ContinuousAt (fun p=>horizonForce (H p) (fun _=>U p) (fun _=>Y p) (γ p) (lam p) c v (z p)) b:=by
  apply continuousAt_pi.mpr
  intro i
  exact (joint_true_normal_operator_continuity U Y u y z i).clm_apply
    (joint_true_horizon_loads_continuity H C γ lam z G A Z n (fun _=>imposed c v) (fun _=>continuousAt_const) i)

theorem joint_true_horizon_seed_continuity (H:P→MatterChart X) (C:JointMatterChartContinuity H b)
    (γ lam z:P→ℂ) (G:ContinuousAt γ b) (A:ContinuousAt lam b) (Z:ContinuousAt z b)
    (n:∀x,schur (H b).toChart (γ b) (lam b) (z b) x≠0)
    (I:Op (Path X)) (U Y:P→Op (Path X)) (u:ContinuousAt U b) (y:ContinuousAt Y b) (c v:ℂ)
    (small:‖horizonOperator (H b) I (fun _=>U b) (fun _=>Y b) (γ b) (lam b) (z b)‖<1)
    (q:P→Three X)
    (row:∀ᶠ p in 𝓝 b,∀i,q p i=normalOp (fun _=>U p) (fun _=>Y p) (z p) i
      (physicalLoads (H p) (γ p) (lam p) (z p) (chartFields I c v (q p)) i)):
    ContinuousAt q b:=by
  let M:=fun p=>horizonOperator (H p) I (fun _=>U p) (fun _=>Y p) (γ p) (lam p) (z p)
  let f:=fun p=>horizonForce (H p) (fun _=>U p) (fun _=>Y p) (γ p) (lam p) c v (z p)
  have MC:=joint_true_horizon_operator_continuity H C γ lam z G A Z n I U Y u y
  have FC:=joint_true_horizon_force_continuity H C γ lam z G A Z n U Y u y c v
  have F:∀ᶠ p in 𝓝 b,M p (q p)+f p=q p:=by
    filter_upwards [row] with p hp
    funext i
    change M p (q p) i+f p i=q p i
    rw [add_comm]
    exact (affine_true_update (H p) I (fun _=>U p) (fun _=>Y p) (γ p) (lam p) c v (z p) (q p) i).trans (hp i).symm
  exact joint_affine_seed_fixedpoint_continuity MC.tendsto FC.tendsto small F F.self_of_nhds

#print axioms joint_true_horizon_seed_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
