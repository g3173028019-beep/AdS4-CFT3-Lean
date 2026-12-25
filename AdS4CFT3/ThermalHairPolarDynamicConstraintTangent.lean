import AdS4CFT3.ThermalHairPolarDynamicPhysicalJets

/-!
# Exact tangency of the original nonstatic diagonal constraint

The diagonal residual is an explicit covector on the five ordinary
physical fields. Differentiating that covector along the actual
Einstein–KG background jets and substituting the exact five-cell
velocity yields a scalar multiple of the diagonal residual itself:
D′=[−rZ+2γr²p²s−4s]/(2rs) D.
This is the precise tangent-space identity needed to transport a
canonical Hamiltonian matrix rather than presuppose arbitrary
physical Cauchy columns. No division by the mode frequency beyond
the original mixed row, or by a frequency-dependent Schur factor,
is introduced.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def dot (a w : Cell):ℂ:=a 0*w 0+a 1*w 1+a 2*w 2+a 3*w 3+a 4*w 4

def diagonalCovector (r d s Z p b γ lam z : ℂ):Cell:=
  pack (Z/(2*r)+lam*d/(2*r^2)-s/r^2+γ*p^2*s)
    (lam*d*Z/(4*z*r^2)+z/r)
    (Z*(Z/(2*s)-1/r)-2*z^2/s-d*(lam+2)/r^2)
    (-γ*Z*p+2*γ*d*b-4*γ*s*p/r)
    (-2*γ*p/r^2)

def lapseJet (r d p γ : ℂ):=d*γ*r*p^2
def redshiftJet (r d s p γ : ℂ):=2*(d+s)/r^2-2*γ*p^2*s

def covectorDirection (r d s Z p b M γ lam z : ℂ):Cell:=
  let dd:=lapseJet r d p γ
  let ds:=speedJet r s Z p γ
  let dz:=redshiftJet r d s p γ
  let dp:=scalarGradientJet r d s Z p b γ
  let db:=M*p
  pack (dz/(2*r)-Z/(2*r^2)+lam*dd/(2*r^2)-lam*d/r^3-ds/r^2+2*s/r^3+
      γ*(2*p*dp*s+p^2*ds))
    (lam*(dd*Z+d*dz)/(4*z*r^2)-lam*d*Z/(2*z*r^3)-z/r^2)
    (dz*(Z/(2*s)-1/r)+Z*(dz/(2*s)-Z*ds/(2*s^2)+1/r^2)+2*z^2*ds/s^2-
      (lam+2)*dd/r^2+2*d*(lam+2)/r^3)
    (-γ*(dz*p+Z*dp)+2*γ*(dd*b+d*db)-4*γ*((ds*p+s*dp)/r-s*p/r^2))
    (-2*γ*dp/r^2+4*γ*p/r^3)

def constraintRate (r s Z p γ : ℂ):=(-Z*r+2*γ*p^2*r^2*s-4*s)/(2*r*s)

theorem residual_covector_exact {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b γ lam : ℂ) (w : Cell):
    diagonal r d s Z p b γ lam z w=dot (diagonalCovector r d s Z p b γ lam z) w:=by
  dsimp [diagonal,offSlope,hamiltonLoad,dot,diagonalCovector,pack]
  field_simp [rn,sn,zn] <;> ring

theorem constraint_tangent_identity {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b M γ lam : ℂ) (w : Cell):
    dot (covectorDirection r d s Z p b M γ lam z) w+
      dot (diagonalCovector r d s Z p b γ lam z)
        (velocity r d s Z p b M γ lam z w)=
      constraintRate r s Z p γ*diagonal r d s Z p b γ lam z w:=by
  rw [residual_covector_exact rn sn zn]
  dsimp [dot,covectorDirection,diagonalCovector,velocity,offSlope,pack,constraintRate,lapseJet,
    speedJet,redshiftJet,scalarGradientJet]
  field_simp [rn,sn,zn] <;> ring

#print axioms residual_covector_exact
#print axioms constraint_tangent_identity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
