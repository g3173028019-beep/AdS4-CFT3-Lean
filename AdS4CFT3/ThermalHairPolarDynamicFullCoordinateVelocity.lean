import AdS4CFT3.ThermalHairPolarDynamicPhysicalJets

/-!
# Complete coordinate evolution with the true symmetric kinetic matrix

The chart's configuration and momentum are separated linearly.
At fixed X,W the velocity variation is exactly the symmetric
frequency-independent kinetic matrix times canonical momentum
variation. The residual drift is explicitly the velocity of
the zero-coordinate-momentum reference minus its known
canonical momentum contribution. Hence the true physical
configuration equations have Hamiltonian block form q′=Dq+KΠ.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

theorem grav_momentum_split (r d s Z p b γ lam z : ℂ) (u : Quad):
    gravMomentum r d s Z p b γ lam z u=
      gravMomentum r d s Z p b γ lam z (configurationOnly u)+
      gravMomentum r d s Z p b γ lam z (momentumOnly u):=by
  dsimp [gravMomentum,configurationOnly,momentumOnly];ring

theorem scalar_momentum_split (r d s Z p b γ lam : ℂ) (u : Quad):
    scalarMomentum r d s Z p b γ lam u=
      scalarMomentum r d s Z p b γ lam (configurationOnly u)+
      scalarMomentum r d s Z p b γ lam (momentumOnly u):=by
  dsimp [scalarMomentum,configurationOnly,momentumOnly];ring

theorem grav_velocity_split (r d s Z p b M γ lam z : ℂ) (u : Quad):
    gravVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z u)=
      gravVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z (configurationOnly u))+
      gravVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z (momentumOnly u)):=by
  dsimp [gravVelocity,restore,lapseRead,configurationOnly,momentumOnly,velocity,offSlope,pack]
  ring

theorem scalar_velocity_split (r d s Z p b M γ lam z : ℂ) (u : Quad):
    scalarVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z u)=
      scalarVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z (configurationOnly u))+
      scalarVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z (momentumOnly u)):=by
  dsimp [scalarVelocity,restore,lapseRead,configurationOnly,momentumOnly,velocity,offSlope,pack]
  ring

def gravDrift (r d s Z p b M γ lam z : ℂ) (u : Quad):ℂ:=
  gravVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z (configurationOnly u))-
    k11 r d s Z lam*gravMomentum r d s Z p b γ lam z (configurationOnly u)-
    k12 r d s Z p lam*scalarMomentum r d s Z p b γ lam (configurationOnly u)

def scalarDrift (r d s Z p b M γ lam z : ℂ) (u : Quad):ℂ:=
  scalarVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z (configurationOnly u))-
    k12 r d s Z p lam*gravMomentum r d s Z p b γ lam z (configurationOnly u)-
    k22 r s p γ lam*scalarMomentum r d s Z p b γ lam (configurationOnly u)

theorem grav_velocity_canonical {r d s Z p b M γ lam z : ℂ}
    (rn : r≠0) (dn : d≠0) (sn : s≠0) (ln : lam≠0) (l2 : lam+2≠0)
    (zn : z≠0) (tn : total r d s Z p γ lam≠0) (u : Quad):
    gravVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z u)=
      gravDrift r d s Z p b M γ lam z u+k11 r d s Z lam*gravMomentum r d s Z p b γ lam z u+
      k12 r d s Z p lam*scalarMomentum r d s Z p b γ lam u:=by
  unfold gravDrift
  rw [grav_velocity_split,grav_momentum_velocity rn dn sn ln l2 zn tn,
    grav_momentum_split _ _ _ _ _ _ _ _ _ u,scalar_momentum_split _ _ _ _ _ _ _ _ u]
  ring

theorem scalar_velocity_canonical {r d s Z p b M γ lam z : ℂ}
    (rn : r≠0) (dn : d≠0) (sn : s≠0) (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0)
    (zn : z≠0) (tn : total r d s Z p γ lam≠0) (u : Quad):
    scalarVelocity r d s Z p b M γ lam z (restore r d s Z p b γ lam z u)=
      scalarDrift r d s Z p b M γ lam z u+k12 r d s Z p lam*gravMomentum r d s Z p b γ lam z u+
      k22 r s p γ lam*scalarMomentum r d s Z p b γ lam u:=by
  unfold scalarDrift
  rw [scalar_velocity_split,kinetic_second_identity rn dn sn gn ln l2 zn tn,
    grav_momentum_split _ _ _ _ _ _ _ _ _ u,scalar_momentum_split _ _ _ _ _ _ _ _ u]
  ring

variable {R : ℝ} {d s Z p b mass : ℝ→ℂ} {γ lam z : ℂ}

theorem actual_canonical_coordinate_jets (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    {w : ℝ→Cell} (W : OnShell R d s Z p b mass γ lam z w)
    (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0) (zn : z≠0) {r : ℝ} (hr : R<r)
    (dn : d r≠0):
    let u:=curve s p z w r
    let P:=gravMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam z u
    let Q:=scalarMomentum r (d r) (s r) (Z r) (p r) (b r) γ lam u
    HasDerivAt (fun t=>(curve s p z w t).grav)
      (gravDrift r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z u+
        k11 r (d r) (s r) (Z r) lam*P+k12 r (d r) (s r) (Z r) (p r) lam*Q) r ∧
    HasDerivAt (fun t=>(curve s p z w t).scalar)
      (scalarDrift r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z u+
        k12 r (d r) (s r) (Z r) (p r) lam*P+k22 r (s r) (p r) γ lam*Q) r:=by
  have rn: (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.background.radius.trans hr).ne'
  have sn:=G.background.positiveSpeed r hr
  have tn:=G.chartTotal r hr
  have e:=actual_chart_reconstruction G W zn hr
  have a:=actual_grav_jet G W zn hr
  have v:=actual_scalar_jet G W hr
  rw [←e,grav_velocity_canonical rn dn sn ln l2 zn tn] at a
  rw [←e,scalar_velocity_canonical rn dn sn gn ln l2 zn tn] at v
  exact ⟨a,v⟩

#print axioms grav_velocity_canonical
#print axioms scalar_velocity_canonical
#print axioms actual_canonical_coordinate_jets
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
