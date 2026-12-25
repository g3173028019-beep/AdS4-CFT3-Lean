import AdS4CFT3.ThermalHairPolarDynamicExplicitGravPotential

/-!
# Closed frequency-independent coordinate drift entries

In the new frequency-reduced geometric chart, the gravitational
configuration column has zero raw C and P̃. The scalar configuration
column is decoded with zero canonical momenta, whose correction is
exactly B(0). This supplies the entire frequency-independent
coordinate drift in compact physical background coefficients,
needed for the remaining S-deformed potential estimate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def gravDrift11 (r d s p γ lam:ℂ):ℂ:=
  -(lam*d+2*γ*r^2*p^2*s)/(2*r*s)

def gravDrift12 (r d s Z p b γ lam:ℂ):ℂ:=
  -γ*r*p-k11 r d s Z lam*formB r d s Z p b γ lam 0

def scalarDrift21 (r d s Z p γ lam:ℂ):ℂ:=
  -r*p*gravAreaBase r d s Z p γ lam

def scalarDrift22 (r d s Z p b γ lam:ℂ):ℂ:=
  -p*hv r d s Z p b γ lam/2+γ*r*p^2-k12 r d s Z p lam*formB r d s Z p b γ lam 0

theorem scalar_config_drift22 {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0):
    scalarDrift r d s Z p b M γ lam z ⟨0,1,0,0⟩=
      -p*hv r d s Z p b γ lam/2+γ*r*p^2-k12 r d s Z p lam*formB r d s Z p b γ lam z:=by
  dsimp [scalarDrift,gravMomentum,scalarMomentum,configurationOnly,scalarVelocity,restore,
    lapseRead,velocity,offSlope,pack]
  field_simp [rn,sn,zn] <;> ring

theorem grav_config_drift12 {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0):
    gravDrift r d s Z p b M γ lam z ⟨0,1,0,0⟩=
      -γ*r*p-k11 r d s Z lam*formB r d s Z p b γ lam z:=by
  unfold gravDrift
  rw [grav_velocity_exact rn sn zn,read_restore sn zn]
  dsimp [configurationOnly,gravMomentum,scalarMomentum]
  ring

theorem grav_drift_reduced_column {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (sn:s≠0) (zn:z≠0) (Tn:total r d s Z p γ lam≠0)
    (en:ell r d s Z lam≠0):
    let u:Quad:=⟨1,0,0,0⟩
    let w:=reducedPhysical r d s Z p b γ lam z u
    gravVelocity r d s Z p b M γ lam z w=gravDrift11 r d s p γ lam ∧
    scalarVelocity r d s Z p b M γ lam z w=scalarDrift21 r d s Z p γ lam:=by
  dsimp only
  constructor
  · rw [reduced_grav_velocity_independent rn sn zn]
    dsimp [gravDrift11];ring
  · rw [grav_column_scalar_exact rn sn zn Tn en]
    dsimp [scalarDrift21];ring

theorem scalar_configuration_drift_frequency_shift {r d s Z p b M γ lam z:ℂ}
    (rn:r≠0) (dn:d≠0) (sn:s≠0) (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) (zn:z≠0)
    (Tn:total r d s Z p γ lam≠0):
    let u:=decode r d s Z p b γ lam 0 (phasePack 0 1 0 0)
    let w:=reducedPhysical r d s Z p b γ lam z u
    gravVelocity r d s Z p b M γ lam z w=gravDrift12 r d s Z p b γ lam ∧
    scalarVelocity r d s Z p b M γ lam z w=scalarDrift22 r d s Z p b γ lam:=by
  dsimp only
  let u:=decode r d s Z p b γ lam 0 (phasePack 0 1 0 0)
  have x:u.grav=0:=rfl
  have y:u.scalar=1:=rfl
  have lift:liftQuadFrequency r d s Z p lam z u=u:=by
    calc
      liftQuadFrequency r d s Z p lam z u=⟨u.grav,u.scalar,u.area,u.normal⟩:=by
        dsimp [liftQuadFrequency];rw [x,mul_zero,add_zero]
      _=u:=by cases u;rfl
  have dt:=determinant_nonzero (b:=b) dn gn ln l2 Tn
  have j:=encode_decode r d s Z p b γ lam 0 dt (phasePack 0 1 0 0)
  have g:gravMomentum r d s Z p b γ lam 0 u=0:=congrFun j 2
  have q:scalarMomentum r d s Z p b γ lam u=0:=congrFun j 3
  have E:gravMomentum r d s Z p b γ lam z u=z^2*freqCross r d s Z p γ lam:=by
    have H:=momentum_coefficient_frequency_difference r d s Z p b γ lam z 0
    unfold gravMomentum at g ⊢
    rw [y] at g ⊢
    linear_combination H+g
  have cf:configurationOnly u=⟨0,1,0,0⟩:=by dsimp [configurationOnly];rw [x,y]
  change gravVelocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u)=_ ∧
    scalarVelocity r d s Z p b M γ lam z (reducedPhysical r d s Z p b γ lam z u)=_
  unfold reducedPhysical;rw [lift,grav_velocity_canonical rn dn sn ln l2 zn Tn,
    scalar_velocity_canonical rn dn sn gn ln l2 zn Tn,E,q,mul_zero,mul_zero,add_zero]
  have H:=momentum_coefficient_frequency_difference r d s Z p b γ lam z 0
  have G0:=grav_config_drift12 (d:=d) (Z:=Z) (p:=p) (b:=b) (M:=M) (γ:=γ) (lam:=lam) rn sn zn
  have S0:=scalar_config_drift22 (d:=d) (Z:=Z) (p:=p) (b:=b) (M:=M) (γ:=γ) (lam:=lam) rn sn zn
  have gc:gravDrift r d s Z p b M γ lam z u=gravDrift r d s Z p b M γ lam z ⟨0,1,0,0⟩:=by
    unfold gravDrift;rw [cf];rfl
  have sc:scalarDrift r d s Z p b M γ lam z u=scalarDrift r d s Z p b M γ lam z ⟨0,1,0,0⟩:=by
    unfold scalarDrift;rw [cf];rfl
  rw [gc,sc,G0,S0]
  dsimp [gravDrift12,scalarDrift22]
  constructor
  · linear_combination -k11 r d s Z lam*H
  · linear_combination -k12 r d s Z p lam*H

#print axioms grav_drift_reduced_column
#print axioms scalar_configuration_drift_frequency_shift
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
