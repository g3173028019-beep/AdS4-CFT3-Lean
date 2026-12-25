import AdS4CFT3.ThermalHairPolarDynamicFullCoordinateVelocity

/-!
# Removing the frequency-dependent drift in the physical canonical chart

Although the kinetic block is frequency independent, the original
Darboux momentum has a z²-dependent coefficient multiplying W.
The geometric scalar velocity has the additional z²-dependent lapse
contribution. The combined drift variation is exactly K times a
symmetric matrix. A canonical momentum shift by z² times that matrix
therefore removes all frequency dependence from the configuration drift.
No assumption about the lower-left block is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def freqCross (r d s Z p γ lam : ℂ):ℂ:=4*γ*p*r^3/total r d s Z p γ lam
def freqDiagonal (r d s Z p γ lam : ℂ):ℂ:=
  -4*d*γ*lam*p^2*r^3/(total r d s Z p γ lam*ell r d s Z lam)

theorem momentum_coefficient_frequency_difference (r d s Z p b γ lam z t : ℂ):
    formB r d s Z p b γ lam z-formB r d s Z p b γ lam t=
      (z^2-t^2)*freqCross r d s Z p γ lam:=by
  dsimp [formB,freqCross]
  ring

theorem grav_drift_frequency_difference {r s z t : ℂ} (rn:r≠0) (sn:s≠0) (zn:z≠0) (tn:t≠0)
    (d Z p b M γ lam : ℂ) (u:Quad):
    gravDrift r d s Z p b M γ lam z u-gravDrift r d s Z p b M γ lam t u=
      -(z^2-t^2)*k11 r d s Z lam*freqCross r d s Z p γ lam*u.scalar:=by
  unfold gravDrift
  rw [grav_velocity_exact rn sn zn,grav_velocity_exact rn sn tn,
      read_restore sn zn,read_restore sn tn]
  have e:=momentum_coefficient_frequency_difference r d s Z p b γ lam z t
  dsimp only [gravMomentum,configurationOnly]
  linear_combination -k11 r d s Z lam*u.scalar*e

theorem scalar_configuration_frequency_difference {r s z t : ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (tn:t≠0)
    (d Z p b M γ lam : ℂ) (u:Quad)
    (Tn:total r d s Z p γ lam≠0):
    scalarVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z (configurationOnly u))-
      scalarVelocity r d s Z p b M γ lam t (restore r d s Z p b γ lam t (configurationOnly u))=
      -(z^2-t^2)*2*r*p/(s*total r d s Z p γ lam)*u.grav:=by
  dsimp [scalarVelocity,restore,configurationOnly,lapseRead,hx,hc,hv,hp,
    velocity,offSlope,pack]
  field_simp [rn,sn,zn,tn,Tn] <;> ring

theorem scalar_drift_frequency_difference {r s z t : ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (tn:t≠0)
    (d Z p b M γ lam : ℂ) (u:Quad) (Tn:total r d s Z p γ lam≠0):
    scalarDrift r d s Z p b M γ lam z u-scalarDrift r d s Z p b M γ lam t u=
      -(z^2-t^2)*(2*r*p/(s*total r d s Z p γ lam)*u.grav+
        k12 r d s Z p lam*freqCross r d s Z p γ lam*u.scalar):=by
  unfold scalarDrift
  have e:=scalar_configuration_frequency_difference rn sn zn tn d Z p b M γ lam u Tn
  have j:=momentum_coefficient_frequency_difference r d s Z p b γ lam z t
  dsimp only [gravMomentum,configurationOnly]
  dsimp only [configurationOnly] at e
  linear_combination e-k12 r d s Z p lam*u.scalar*j

theorem symmetric_frequency_shift_entries {r d s Z p γ lam : ℂ}
    (rn:r≠0) (dn:d≠0) (sn:s≠0) (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0)
    (Tn:total r d s Z p γ lam≠0) (en:ell r d s Z lam≠0):
    k11 r d s Z lam*freqDiagonal r d s Z p γ lam-
        k12 r d s Z p lam*freqCross r d s Z p γ lam=0 ∧
    k12 r d s Z p lam*freqDiagonal r d s Z p γ lam-
        k22 r s p γ lam*freqCross r d s Z p γ lam=
        -2*r*p/(s*total r d s Z p γ lam):=by
  constructor <;> dsimp [k11,k12,k22,freqDiagonal,freqCross] <;>
    field_simp [rn,dn,sn,gn,ln,l2,Tn,en] <;> ring

def shiftedGravDrift (r d s Z p b M γ lam z : ℂ) (u:Quad):ℂ:=
  gravDrift r d s Z p b M γ lam z u-
    z^2*(k11 r d s Z lam*(freqDiagonal r d s Z p γ lam*u.grav-
      freqCross r d s Z p γ lam*u.scalar)-k12 r d s Z p lam*freqCross r d s Z p γ lam*u.grav)

def shiftedScalarDrift (r d s Z p b M γ lam z : ℂ) (u:Quad):ℂ:=
  scalarDrift r d s Z p b M γ lam z u-
    z^2*(k12 r d s Z p lam*(freqDiagonal r d s Z p γ lam*u.grav-
      freqCross r d s Z p γ lam*u.scalar)-k22 r s p γ lam*freqCross r d s Z p γ lam*u.grav)

theorem shifted_coordinate_drift_frequency_independent {r d s Z p b M γ lam z t : ℂ}
    (rn:r≠0) (dn:d≠0) (sn:s≠0) (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0)
    (zn:z≠0) (tn:t≠0) (Tn:total r d s Z p γ lam≠0) (en:ell r d s Z lam≠0) (u:Quad):
    shiftedGravDrift r d s Z p b M γ lam z u=shiftedGravDrift r d s Z p b M γ lam t u ∧
    shiftedScalarDrift r d s Z p b M γ lam z u=shiftedScalarDrift r d s Z p b M γ lam t u:=by
  obtain ⟨a,c⟩:=symmetric_frequency_shift_entries rn dn sn gn ln l2 Tn en
  have h:=grav_drift_frequency_difference rn sn zn tn d Z p b M γ lam u
  have j:=scalar_drift_frequency_difference rn sn zn tn d Z p b M γ lam u Tn
  constructor
  · unfold shiftedGravDrift
    linear_combination h-(z^2-t^2)*u.grav*a
  · unfold shiftedScalarDrift
    linear_combination j-(z^2-t^2)*u.grav*c

#print axioms shifted_coordinate_drift_frequency_independent
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
