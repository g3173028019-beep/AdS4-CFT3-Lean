import AdS4CFT3.ThermalHairPolarJointPhysicalSlotContinuity

/-! Joint continuity of all original physical horizon normal loads and columns. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {X B:Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace B] {b:B}

theorem joint_true_horizon_loads_continuity (H:B→MatterChart X) (P:JointMatterChartContinuity H b)
    (γ lam z:B→ℂ) (G:ContinuousAt γ b) (A:ContinuousAt lam b) (Z:ContinuousAt z b)
    (n:∀x,schur (H b).toChart (γ b) (lam b) (z b) x≠0)
    (q:B→Four X) (Q:∀j,ContinuousAt (fun x=>q x j) b) (i:Fin 3):
    ContinuousAt (fun x=>physicalLoads (H x) (γ x) (lam x) (z x) (q x) i) b:=by
  have J:=joint_horizon_geometric_slots_continuity H P γ lam z G A Z n (fun x=>q x 0) (fun x=>q x 1) (fun x=>q x 2) (fun x=>q x 3) (Q 0) (Q 1) (Q 2) (Q 3)
  have g:=joint_horizon_lift_continuous (X:=X) γ G
  have l:=joint_horizon_lift_continuous (X:=X) lam A
  have z0:=joint_horizon_lift_continuous (X:=X) z Z
  have r:=P.radius
  have d:=P.lapse
  have s:=P.speed
  have p:=P.profile
  have m:=P.mass
  have M:ContinuousAt (fun x=>effectiveMass (H x) (γ x) (lam x) (z x)) b:=by
    unfold effectiveMass
    exact ((d.mul (l.add ((r.pow 2).mul m))).add ((((continuousAt_const.mul g).mul (r.pow 2)).mul s).mul (p.pow 2))).sub ((continuousAt_const.mul z0).mul r)
  fin_cases i
  · exact J.2
  · exact (M.mul (Q 1)).sub (P.metricMix.mul J.1)
  · exact ((continuousAt_const.mul J.2).sub (((continuousAt_const.mul g).mul p).mul (Q 1)))

theorem joint_true_horizon_column_continuity (H:B→MatterChart X) (P:JointMatterChartContinuity H b)
    (γ lam z:B→ℂ) (G:ContinuousAt γ b) (A:ContinuousAt lam b) (Z:ContinuousAt z b)
    (n:∀x,schur (H b).toChart (γ b) (lam b) (z b) x≠0) (i:Fin 3) (j:Fin 4):
    ContinuousAt (fun x=>geometricColumn (H x) (γ x) (lam x) (z x) i j) b:=
  joint_true_horizon_loads_continuity H P γ lam z G A Z n (fun _=>unitColumn j) (fun _=>continuousAt_const) i

#print axioms joint_true_horizon_column_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
