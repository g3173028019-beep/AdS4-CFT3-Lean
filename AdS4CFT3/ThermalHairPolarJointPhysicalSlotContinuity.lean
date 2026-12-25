import AdS4CFT3.ThermalHairPolarJointPhysicalSchurContinuity

/-! Joint continuity of the actual original metric/area slots with the true Schur ring inverse. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {X B:Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace B] {b:B}

set_option maxHeartbeats 850000 in
theorem joint_horizon_geometric_slots_continuity (H:B→MatterChart X) (P:JointMatterChartContinuity H b)
    (γ lam z:B→ℂ) (G:ContinuousAt γ b) (A:ContinuousAt lam b) (Z:ContinuousAt z b)
    (n:∀x,schur (H b).toChart (γ b) (lam b) (z b) x≠0)
    (C v Y u:B→Path X) (c:ContinuousAt C b) (h:ContinuousAt v b) (y:ContinuousAt Y b) (u0:ContinuousAt u b):
    ContinuousAt (fun x=>metricSlot (H x).toChart (γ x) (lam x) (z x) (C x) (v x) (Y x) (u x)) b ∧
    ContinuousAt (fun x=>areaSlot (H x).toChart (γ x) (lam x) (z x) (C x) (v x) (Y x) (u x)) b:=by
  have gu:=nonvanishing_gives_unit _ n
  have iv:ContinuousAt (Ring.inverse:Path X→Path X) (schur (H b).toChart (γ b) (lam b) (z b)):=(analyticAt_inverse (𝕜:=ℂ) gu.unit).continuousAt
  have inv:ContinuousAt (fun x=>Ring.inverse (schur (H x).toChart (γ x) (lam x) (z x))) b:=
    iv.tendsto.comp (joint_horizon_schur_continuity H P γ lam z G A Z).tendsto
  have g:=joint_horizon_lift_continuous (X:=X) γ G
  have l:=joint_horizon_lift_continuous (X:=X) lam A
  have f:=joint_horizon_lift_continuous (X:=X) z Z
  have e:=P.invRadius
  have d:=P.lapse
  have s:=P.speed
  have r:=P.redshift
  have p:=P.profile
  have pot:=P.potentialSlope
  have e2:ContinuousAt (fun x=>(H x).invRadius^2) b:=e.pow 2
  have s2:ContinuousAt (fun x=>(H x).speed^2) b:=s.pow 2
  have LD:ContinuousAt (fun x=>lift (lam x)*(H x).lapse) b:=l.mul d
  have LDSEY:ContinuousAt (fun x=>lift (lam x)*(H x).lapse*(H x).speed^2*(H x).invRadius^2*Y x) b:=((LD.mul s2).mul e2).mul y
  have halfMetric:ContinuousAt (fun x=>(1/2:ℂ) • (lift (lam x)*(H x).lapse*(H x).speed^2*(H x).invRadius^2*Y x)) b:=LDSEY.const_smul (1/2:ℂ)
  have LDE:ContinuousAt (fun x=>lift (lam x)*(H x).lapse*(H x).invRadius^2) b:=LD.mul e2
  have halfArea:ContinuousAt (fun x=>(1/2:ℂ) • (lift (lam x)*(H x).lapse*(H x).invRadius^2)) b:=LDE.const_smul (1/2:ℂ)
  have M:ContinuousAt (fun x=>metricForce (H x).toChart (γ x) (lam x) (z x) (C x) (v x) (Y x)) b:=by
    unfold metricForce half
    change ContinuousAt (fun x=>lift (z x)*(2*lift (z x)-(H x).redshift+2*(H x).speed*(H x).invRadius)*C x+
      2*lift (γ x)*lift (z x)*(H x).speed*(H x).profile*v x-(1/2:ℂ) • (lift (lam x)*(H x).lapse*(H x).speed^2*(H x).invRadius^2*Y x)) b
    exact (((f.mul (((continuousAt_const.mul f).sub r).add ((continuousAt_const.mul s).mul e))).mul c).add
      (((((continuousAt_const.mul g).mul f).mul s).mul p).mul h)).sub
      halfMetric
  have Q:ContinuousAt (fun x=>areaForce (H x).toChart (γ x) (lam x) (z x) (C x) (v x) (Y x) (u x)) b:=by
    unfold areaForce half
    change ContinuousAt (fun x=>((H x).lapse*(lift (lam x)+2)*(H x).invRadius^2-2*lift (z x)*(H x).invRadius)*C x+
      (H x).speed*((1/2:ℂ) • (lift (lam x)*(H x).lapse*(H x).invRadius^2)-lift (z x)*(H x).invRadius)*Y x-
      (2*lift (γ x)*(H x).lapse*(H x).potentialSlope-4*lift (γ x)*(H x).speed*(H x).profile*(H x).invRadius)*v x+
      2*lift (γ x)*(H x).speed*(H x).profile*u x) b
    exact (((((d.mul (l.add continuousAt_const)).mul (e.pow 2)).sub ((continuousAt_const.mul f).mul e)).mul c).add
      ((s.mul (halfArea.sub (f.mul e))).mul y)).sub
      (((((continuousAt_const.mul g).mul d).mul pot).sub ((((continuousAt_const.mul g).mul s).mul p).mul e)).mul h) |>.add
      ((((continuousAt_const.mul g).mul s).mul p).mul u0)
  constructor
  · unfold metricSlot
    exact inv.mul (((r.add (continuousAt_const.mul f)).mul M).add (((continuousAt_const.mul f).mul s).mul Q))
  · unfold areaSlot
    have HC:ContinuousAt (fun x=>hGap (H x).toChart (lam x) (z x)) b:=by
      unfold hGap half
      change ContinuousAt (fun x=>(1/2:ℂ) • (lift (lam x)*(H x).lapse*(H x).invRadius^2)+lift (z x)*(H x).invRadius) b
      exact halfArea.add (f.mul e)
    have GC:ContinuousAt (fun x=>gCoef (H x).toChart (γ x)) b:=by
      unfold gCoef
      change ContinuousAt (fun x=>(H x).invRadius^2-lift (γ x)*(H x).profile^2) b
      exact (e.pow 2).sub (g.mul (p.pow 2))
    exact inv.mul ((GC.mul M).add (HC.mul Q))

#print axioms joint_horizon_geometric_slots_continuity

end AdS4CFT3.Scalar.Thermal.Polar.Frequency
