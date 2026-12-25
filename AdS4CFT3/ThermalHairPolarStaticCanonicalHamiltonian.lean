import AdS4CFT3.ThermalHairPolarStaticHamiltonianCore

/-!
# Static canonical variables and the exact coupled Hamiltonian

The static cut pairing gives the canonical transformation
  q=(H,φ), P=a C+b φ+c Π, Q=2γ Π.
Both kinetic coefficients are positive on every actual exterior
with γ,S>0. The symmetric potential has the explicit background
coupling -2γr²(p Z-D V′). This is a coupled Hamiltonian even for
finite scalar hair, not two independent vacuum master equations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Complex

structure Canonical where
  x : ℂ
  y : ℂ
  P : ℂ
  Q : ℂ

def canonical (r d s Z p b γ lam : ℂ) (u : State) : Canonical :=
  ⟨u.lapse,u.matter,areaCoeff d s Z lam*u.area+metricMatterCoeff r d s Z p b γ*u.matter+
    metricNormalCoeff s Z p γ*u.normal,2*γ*u.normal⟩

def reconstruct (r d s Z p b γ lam : ℂ) (q : Canonical) : State :=
  let n:=q.Q/(2*γ)
  ⟨q.x,(q.P-metricMatterCoeff r d s Z p b γ*q.y-metricNormalCoeff s Z p γ*n)/areaCoeff d s Z lam,q.y,n⟩

theorem reconstruct_canonical {r d s Z p b γ lam : ℂ} (gn : γ≠0) (an : areaCoeff d s Z lam≠0) (u : State) :
    reconstruct r d s Z p b γ lam (canonical r d s Z p b γ lam u)=u :=by
  rcases u with ⟨H,C,V,P⟩
  dsimp [canonical,reconstruct]
  congr 1 <;> field_simp [gn,an] <;> ring

theorem canonical_reconstruct {r d s Z p b γ lam : ℂ} (gn : γ≠0) (an : areaCoeff d s Z lam≠0) (u : Canonical) :
    canonical r d s Z p b γ lam (reconstruct r d s Z p b γ lam u)=u:=by
  rcases u with ⟨H,V,P,Q⟩
  dsimp [canonical,reconstruct]
  congr 1 <;> field_simp [gn,an] <;> ring

def standardForm (q a : Canonical) :=alt q.x q.P a.x a.P+alt q.y q.Q a.y a.Q

theorem actual_Darboux (r d s Z p b γ lam : ℂ) (u v : State) :
    standardForm (canonical r d s Z p b γ lam u) (canonical r d s Z p b γ lam v)=physicalForm r d s Z p b γ lam u v:=by
  dsimp [standardForm,canonical,physicalForm,symplectic,alt];ring

def metricDrift (r d s Z p γ lam : ℂ):=
  (Z^2*r^2+d*lam*s+2*γ*p^2*r^2*s^2-2*s^2)/(Z*r^2*s)
def gravityPotential (r d s Z p b γ lam : ℂ):=
  -s*(4*Z^2*γ*p^2*r^4-4*Z*b*d*γ*p*r^4+d^2*lam^2+2*d^2*lam+
    2*d*γ*lam*p^2*r^2*s+4*d*γ*p^2*r^2*s-2*d*lam*s-4*d*s)/(2*Z^2*r^2)
def mixingPotential (r d Z p b γ : ℂ):= -2*γ*r^2*(p*Z-d*b)
def scalarPotential (r d s p M γ lam : ℂ):=2*γ*(d*(lam+r^2*M)+4*γ*p^2*r^2*s)

def canonicalVelocity (r d s Z p b M γ lam : ℂ) (q : Canonical) : Canonical :=
  ⟨-metricDrift r d s Z p γ lam*q.x+2*q.P/(r^2*s),q.Q/(2*γ*r^2*s),
    gravityPotential r d s Z p b γ lam*q.x+mixingPotential r d Z p b γ*q.y+
      metricDrift r d s Z p γ lam*q.P,
    mixingPotential r d Z p b γ*q.x+scalarPotential r d s p M γ lam*q.y⟩

def canonicalCoefficientJet (r d s Z p b M γ lam : ℂ) (u : State) : Canonical :=
  ⟨0,0,areaCoeffJ r d s Z p γ lam*u.area+metricMatterCoeffJ r d s Z p b M γ*u.matter+
      metricNormalCoeffJ r d s Z p b γ*u.normal,0⟩

def canAdd (u v : Canonical) : Canonical:=⟨u.x+v.x,u.y+v.y,u.P+v.P,u.Q+v.Q⟩

set_option maxHeartbeats 1000000 in
theorem actual_canonical_velocity {r s Z γ : ℂ} (rn : r≠0) (sn : s≠0) (zn : Z≠0) (gn : γ≠0)
    (d p b M lam : ℂ) (u : State) :
    canAdd (canonicalCoefficientJet r d s Z p b M γ lam u)
       (canonical r d s Z p b γ lam (evolution r d s Z p b M γ lam u))=
    canonicalVelocity r d s Z p b M γ lam (canonical r d s Z p b γ lam u) :=by
  dsimp [canAdd,canonicalCoefficientJet,canonical,canonicalVelocity,evolution]
  congr 1
  all_goals try dsimp [areaCoeff,metricMatterCoeff,metricNormalCoeff,areaCoeffJ,metricMatterCoeffJ,
    metricNormalCoeffJ,speedJ,lapseJ,redshiftJ,profileJ,areaVelocity,metricDrift,gravityPotential,
    mixingPotential,scalarPotential]
  all_goals field_simp [rn,sn,zn,gn] <;> ring

#print axioms actual_Darboux
#print axioms actual_canonical_velocity
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
