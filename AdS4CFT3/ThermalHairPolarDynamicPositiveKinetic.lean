import AdS4CFT3.ThermalHairPolarDynamicCanonicalForm

/-!
# The actual finite-hair dynamical canonical kinetic matrix

Differentiating X and W along the physical five-cell system and the
actual radial background jets yields a symmetric canonical kinetic
matrix which is independent of z and its sign. Its exact entries
are K11=L²/(2d²λs(λ+2)), K12=−pL/(2ds(λ+2)), and
K22=(γλp²r²+λ+2)/(2γr²s(λ+2)). This verifies the positive
dynamical highest-momentum sector of the nonextremal hyperbolic
Einstein–KG problem, not positivity of the complete potential,
nor yet a growing-mode exclusion theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def speedJet (r s Z p γ : ℂ):=Z-γ*r*p^2*s
def scalarGradientJet (r d s Z p b γ : ℂ):=d*b/s-2*p/r-Z*p/s+γ*r*p^3

def gravVelocity (r d s Z p b M γ lam z : ℂ) (w : Cell):ℂ:=
  w 2+r*(velocity r d s Z p b M γ lam z w) 2-
    (speedJet r s Z p γ*w 1+s*(velocity r d s Z p b M γ lam z w) 1)/(2*z)
def scalarVelocity (r d s Z p b M γ lam z : ℂ) (w : Cell):ℂ:=
  (velocity r d s Z p b M γ lam z w) 3-
    (p+r*scalarGradientJet r d s Z p b γ)*w 2-r*p*(velocity r d s Z p b M γ lam z w) 2

def k11 (r d s Z lam : ℂ):=ell r d s Z lam^2/(2*d^2*lam*s*(lam+2))
def k12 (r d s Z p lam : ℂ):= -p*ell r d s Z lam/(2*d*s*(lam+2))
def k22 (r s p γ lam : ℂ):=(γ*lam*p^2*r^2+lam+2)/(2*γ*r^2*s*(lam+2))

theorem grav_velocity_exact {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b M γ lam : ℂ) (w : Cell):
    gravVelocity r d s Z p b M γ lam z w=
      ell r d s Z lam*(read r s p z w).area/(2*s)-
      (lam*d+2*γ*r^2*p^2*s)*(read r s p z w).grav/(2*r*s)-
      γ*r*p*(read r s p z w).scalar:=by
  dsimp [gravVelocity,speedJet,read,ell,velocity,offSlope,pack]
  field_simp [rn,sn,zn] <;> ring

def configurationOnly (u : Quad):Quad:=⟨u.grav,u.scalar,0,0⟩
def momentumOnly (u : Quad):Quad:=⟨0,0,u.area,u.normal⟩

theorem kinetic_first_identity {r d s Z p b γ lam z : ℂ}
    (dn : d≠0) (sn : s≠0) (ln : lam≠0) (l2 : lam+2≠0)
    (tn : total r d s Z p γ lam≠0) (u : Quad):
    ell r d s Z lam*u.area/(2*s)=
      k11 r d s Z lam*gravMomentum r d s Z p b γ lam z (momentumOnly u)+
      k12 r d s Z p lam*scalarMomentum r d s Z p b γ lam (momentumOnly u):=by
  dsimp [k11,k12,gravMomentum,scalarMomentum,momentumOnly,formA,formB,formC,formD,formK]
  field_simp [dn,sn,ln,l2,tn]
  dsimp [total,ell];ring

theorem kinetic_second_identity {r d s Z p b γ lam z : ℂ}
    (rn : r≠0) (dn : d≠0) (sn : s≠0) (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0)
    (zn : z≠0) (tn : total r d s Z p γ lam≠0) (M : ℂ) (u : Quad):
    scalarVelocity r d s Z p b M γ lam z
      (restore r d s Z p b γ lam z (momentumOnly u))=
      k12 r d s Z p lam*gravMomentum r d s Z p b γ lam z (momentumOnly u)+
      k22 r s p γ lam*scalarMomentum r d s Z p b γ lam (momentumOnly u):=by
  dsimp [scalarVelocity,scalarGradientJet,restore,momentumOnly,lapseRead,hx,hc,hv,hp,
    velocity,offSlope,pack,k12,k22,gravMomentum,scalarMomentum,formA,formB,formC,formD,formK]
  field_simp [rn,dn,sn,gn,ln,l2,zn,tn]
  dsimp [total,ell];ring

theorem grav_momentum_velocity {r d s Z p b γ lam z : ℂ}
    (rn : r≠0) (dn : d≠0) (sn : s≠0) (ln : lam≠0) (l2 : lam+2≠0)
    (zn : z≠0) (tn : total r d s Z p γ lam≠0) (M : ℂ) (u : Quad):
    gravVelocity r d s Z p b M γ lam z
      (restore r d s Z p b γ lam z (momentumOnly u))=
      k11 r d s Z lam*gravMomentum r d s Z p b γ lam z (momentumOnly u)+
      k12 r d s Z p lam*scalarMomentum r d s Z p b γ lam (momentumOnly u):=by
  rw [grav_velocity_exact rn sn zn,read_restore sn zn]
  dsimp only [momentumOnly];simp only [mul_zero,zero_div,sub_zero]
  exact kinetic_first_identity dn sn ln l2 tn u

theorem kinetic_det (r d s Z p γ lam : ℂ)
    (rn : r≠0) (dn : d≠0) (sn : s≠0) (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0):
    k11 r d s Z lam*k22 r s p γ lam-k12 r d s Z p lam^2=
      ell r d s Z lam^2/(4*d^2*γ*lam*r^2*s^2*(lam+2)):=by
  dsimp [k11,k12,k22]
  field_simp [rn,dn,sn,gn,ln,l2] <;> ring

#print axioms grav_velocity_exact
#print axioms kinetic_second_identity
#print axioms kinetic_det
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
