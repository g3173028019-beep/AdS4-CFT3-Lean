import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkDensityMatrixBridge
/-!
# All-index genuine covariant Maxwell stress Hodge variation
The checked direct density-to-covariant rows and actual physical
conformal factor close all sixteen Einstein stress components.
-/
noncomputable section
set_option maxHeartbeats 500000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat Polar.EFCovariant

theorem actual_covariant_density_bridge_all (f q b:ℂ) (h:EFMetricTangent) (F:Two) (i j:Fin 4):
    actualCovariantDensityBridge f q b h F i j:=
  actual_covariant_density_bridge_matrix f q b h F i j

theorem actual_covariant_stress_duality {u:ℂ} (u0:u≠0) (f a c b:ℂ) (h:EFMetricTangent)
    (F:Two) (angle:c^2+b^2=1) (i j:Fin 4):
    let P:=actualFieldTangentPair f a 0 h F
    let Q:=rotate c b P
    stressVar (actualPhysicalStressJet u f) (actualPhysicalTangentJet u h)
      (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*a) (b*a))) (AdS4CFT3.Planar.Dyon.entry Q.F) i j=
    stressVar (actualPhysicalStressJet u f) (actualPhysicalTangentJet u h)
      (AdS4CFT3.Planar.Dyon.entry (chargeTwo a 0)) (AdS4CFT3.Planar.Dyon.entry F) i j:=by
  let P:=actualFieldTangentPair f a 0 h F
  let Q:=rotate c b P
  have D1:Q.J=actualDensityTangent f (c*a) (b*a) h Q.F:=actual_density_tangent_rotate f a c b h F
  have D2:actualFieldTangentPair f (c*a) (b*a) h Q.F=Q:=by
    unfold actualFieldTangentPair
    rw [←D1]
  have D3:rotate c b (actualBackgroundPair f a 0)=actualBackgroundPair f (c*a) (b*a):=
    charge_background_rotate f a c b
  change stressVar (actualPhysicalStressJet u f) (actualPhysicalTangentJet u h)
      (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*a) (b*a))) (AdS4CFT3.Planar.Dyon.entry Q.F) i j=
    stressVar (actualPhysicalStressJet u f) (actualPhysicalTangentJet u h)
      (AdS4CFT3.Planar.Dyon.entry (chargeTwo a 0)) (AdS4CFT3.Planar.Dyon.entry F) i j
  rw [physical_density_stress_scale u0,physical_density_stress_scale u0]
  apply congrArg (fun x:ℂ=>u^2*x)
  have L:=actual_covariant_density_bridge_all f (c*a) (b*a) h Q.F i j
  have R:=actual_covariant_density_bridge_all f a 0 h F i j
  unfold actualCovariantDensityBridge at L R
  change stressVar (actualBarredStressJet f) (actualBarredTangentJet h)
      (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*a) (b*a))) (AdS4CFT3.Planar.Dyon.entry Q.F) i j=_
  rw [L,R,D2,←D3]
  exact covariant_density_tangent_rotation f c b h (actualBackgroundPair f a 0) P i j angle

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
