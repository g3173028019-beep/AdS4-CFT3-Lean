import AdS4CFT3.ThermalHairPolarDynamicRegularizedStaticFrequency
import AdS4CFT3.ThermalHairPolarDynamicConstraintTangent

/-!
# Diagonal Einstein constraint tangency through zero frequency

In the original shift-regularized chart the residual
covector, its radial jet, and the velocity are all
polynomial in q=z². Their exact tangent identity
therefore also holds at q=0, without imposing an
arbitrary diagonal constraint on a regularized static
limit. The frequency-independent propagation factor
is identical to the true original Einstein one.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency

def regularCovector (r d s Z p b γ l q:ℂ):Cell:=
  pack (Z/(2*r)+l*d/(2*r^2)-s/r^2+γ*p^2*s)
    (l*d*Z/(4*r^2)+q/r)
    (Z*(Z/(2*s)-1/r)-2*q/s-d*(l+2)/r^2)
    (-γ*Z*p+2*γ*d*b-4*γ*s*p/r)
    (-2*γ*p/r^2)

def regularCovectorDirection (r d s Z p b M γ l q:ℂ):Cell:=
  let dd:=lapseJet r d p γ
  let ds:=speedJet r s Z p γ
  let dz:=redshiftJet r d s p γ
  let dp:=scalarGradientJet r d s Z p b γ
  let db:=M*p
  pack (dz/(2*r)-Z/(2*r^2)+l*dd/(2*r^2)-l*d/r^3-ds/r^2+2*s/r^3+
      γ*(2*p*dp*s+p^2*ds))
    (l*(dd*Z+d*dz)/(4*r^2)-l*d*Z/(2*r^3)-q/r^2)
    (dz*(Z/(2*s)-1/r)+Z*(dz/(2*s)-Z*ds/(2*s^2)+1/r^2)+2*q*ds/s^2-
      (l+2)*dd/r^2+2*d*(l+2)/r^3)
    (-γ*(dz*p+Z*dp)+2*γ*(dd*b+d*db)-4*γ*((ds*p+s*dp)/r-s*p/r^2))
    (-2*γ*dp/r^2+4*γ*p/r^3)

theorem regular_residual_covector_exact {r s:ℂ} (rn:r≠0) (sn:s≠0)
    (d Z p b γ l q:ℂ) (u:Cell):
    regularConstraint r d s Z p b γ l q u=dot (regularCovector r d s Z p b γ l q) u:=by
  dsimp [regularConstraint,regularOffSlope,regularHamiltonianLoad,dot,regularCovector,pack]
  field_simp [rn,sn] <;> ring

theorem regular_constraint_tangent_identity {r s:ℂ} (rn:r≠0) (sn:s≠0)
    (d Z p b M γ l q:ℂ) (u:Cell):
    dot (regularCovectorDirection r d s Z p b M γ l q) u+
      dot (regularCovector r d s Z p b γ l q) (regularVelocity r d s Z p b M γ l q u)=
      constraintRate r s Z p γ*regularConstraint r d s Z p b γ l q u:=by
  rw [regular_residual_covector_exact rn sn]
  dsimp [dot,regularCovectorDirection,regularCovector,regularVelocity,regularOffSlope,pack,
    constraintRate,lapseJet,speedJet,redshiftJet,scalarGradientJet]
  field_simp [rn,sn] <;> ring

#print axioms regular_constraint_tangent_identity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
