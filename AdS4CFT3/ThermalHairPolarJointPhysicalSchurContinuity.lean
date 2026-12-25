import AdS4CFT3.ThermalHairPolarSpectralDrives
import AdS4CFT3.ThermalHairPolarJointCompactSlabProfiles

/-! # Joint norm continuity of the genuine Schur horizon columns

Frequency continuity alone is insufficient for persistence
of the source determinant in an actual varying background.
Every coefficient in the original area, shift and KG loads
is a continuous algebraic function of the physical compact
paths and frequency, provided the one common Schur matrix
is invertible at the reference slab. The resulting column
paths are jointly continuous in the true sup norm.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

variable {X B:Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace B] {b:B}

structure JointMatterChartContinuity (H:B→MatterChart X) (b:B):Prop where
  radius : ContinuousAt (fun x=>(H x).radius) b
  invRadius : ContinuousAt (fun x=>(H x).invRadius) b
  lapse : ContinuousAt (fun x=>(H x).lapse) b
  speed : ContinuousAt (fun x=>(H x).speed) b
  redshift : ContinuousAt (fun x=>(H x).redshift) b
  profile : ContinuousAt (fun x=>(H x).profile) b
  potentialSlope : ContinuousAt (fun x=>(H x).potentialSlope) b
  mass : ContinuousAt (fun x=>(H x).mass) b
  metricMix : ContinuousAt (fun x=>(H x).metricMix) b

theorem joint_horizon_lift_continuous (z:B→ℂ) (Z:ContinuousAt z b):ContinuousAt (fun x=>(lift (z x):Path X)) b:=
  (lift_analytic (X:=X) (z b)).continuousAt.comp Z

set_option maxHeartbeats 500000 in
private theorem joint_physical_schur_algebra
    (d s Z p r γ lam z:B→Path X)
    (D:ContinuousAt d b) (S:ContinuousAt s b) (V:ContinuousAt Z b) (P:ContinuousAt p b)
    (R:ContinuousAt r b) (G:ContinuousAt γ b) (L:ContinuousAt lam b) (F:ContinuousAt z b):
    ContinuousAt (fun x=>((1/2:ℂ) • (lam x*d x*(r x)^2)+z x*r x)*(Z x+2*z x)-
      2*z x*s x*((r x)^2-γ x*(p x)^2)) b:=by
  have LD:ContinuousAt (fun x=>lam x*d x) b:=L.mul D
  have R2:ContinuousAt (fun x=>(r x)^2) b:=R.pow 2
  have LDR:ContinuousAt (fun x=>lam x*d x*(r x)^2) b:=LD.mul R2
  have A:ContinuousAt (fun x=>(1/2:ℂ) • (lam x*d x*(r x)^2)) b:=LDR.const_smul (1/2:ℂ)
  have H:ContinuousAt (fun x=>(1/2:ℂ) • (lam x*d x*(r x)^2)+z x*r x) b:=A.add (F.mul R)
  have T:ContinuousAt (fun x=>Z x+2*z x) b:=V.add (continuousAt_const.mul F)
  have P2:ContinuousAt (fun x=>(p x)^2) b:=P.pow 2
  have B:ContinuousAt (fun x=>(r x)^2-γ x*(p x)^2) b:=R2.sub (G.mul P2)
  have C:ContinuousAt (fun x=>2*z x*s x) b:=(continuousAt_const.mul F).mul S
  exact (H.mul T).sub (C.mul B)

set_option maxHeartbeats 500000 in
theorem joint_horizon_schur_continuity (H:B→MatterChart X) (P:JointMatterChartContinuity H b)
    (γ lam z:B→ℂ) (G:ContinuousAt γ b) (A:ContinuousAt lam b) (Z:ContinuousAt z b):
    ContinuousAt (fun x=>schur (H x).toChart (γ x) (lam x) (z x)) b:=by
  have C:=joint_physical_schur_algebra
    (fun x=>(H x).lapse) (fun x=>(H x).speed) (fun x=>(H x).redshift)
    (fun x=>(H x).profile) (fun x=>(H x).invRadius)
    (fun x=>lift (γ x)) (fun x=>lift (lam x)) (fun x=>lift (z x))
    P.lapse P.speed P.redshift P.profile P.invRadius
    (joint_horizon_lift_continuous (X:=X) γ G) (joint_horizon_lift_continuous (X:=X) lam A)
    (joint_horizon_lift_continuous (X:=X) z Z)
  exact C

theorem joint_horizon_schur_unit (H:B→MatterChart X) (P:JointMatterChartContinuity H b)
    (γ lam z:B→ℂ) (G:ContinuousAt γ b) (A:ContinuousAt lam b) (Z:ContinuousAt z b)
    (n:∀x,schur (H b).toChart (γ b) (lam b) (z b) x≠0):
    ∀ᶠ x in 𝓝 b,IsUnit (schur (H x).toChart (γ x) (lam x) (z x)):=
  (joint_horizon_schur_continuity H P γ lam z G A Z).eventually (Units.isOpen.mem_nhds (nonvanishing_gives_unit _ n))

#print axioms joint_horizon_schur_continuity

end AdS4CFT3.Scalar.Thermal.Polar.Frequency
