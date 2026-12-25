import AdS4CFT3.ThermalHairPolarStaticCanonicalHamiltonian
import AdS4CFT3.ThermalHairPolarStaticCurrentConservation
import AdS4CFT3.ThermalHairPolarStaticEnergyCriterion

/-!
# The canonical Hamiltonian velocity is the actual derivative

Differentiate the r-dependent canonical transformation, including each
of its three geometric coefficients. This is the differential bridge
from the original static wave to the deformed variational identity;
an instantaneous symplectic change of coordinates alone would not
justify treating its radial derivative as Hamilton's equations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology

def canonicalCurve (d s Z p b : ℝ→ℂ) (γ lam : ℂ) (u : ℝ→State) (r : ℝ) :=
  canonical r (d r) (s r) (Z r) (p r) (b r) γ lam (u r)

theorem canonical_actual_jet {r : ℝ} {d s Z p b M : ℝ→ℂ} {γ lam : ℂ}
    (G : Geometry r d s Z p b M γ) (rn : (r:ℂ)≠0) (sn : s r≠0) (zn : Z r≠0) (gn : γ≠0)
    {u : ℝ→State} (U : Jets r u (evolution r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam (u r))) :
    CanonicalJets r (canonicalCurve d s Z p b γ lam u)
      (canonicalVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam (canonicalCurve d s Z p b γ lam u r)) :=by
  let v:=evolution r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam (u r)
  have eq:=actual_canonical_velocity rn sn zn gn (d r) (p r) (b r) (M r) lam (u r)
  change CanonicalJets r _ (canonicalVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam
    (canonical r (d r) (s r) (Z r) (p r) (b r) γ lam (u r)))
  rw [←eq]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [canonicalCoefficientJet,canAdd,canonical,canonicalCurve,zero_add] using U.lapse
  · simpa only [canonicalCoefficientJet,canAdd,canonical,canonicalCurve,zero_add] using U.matter
  · have A:=(area_coefficient_jet G zn lam).fun_mul U.area
    have B:=(matter_coefficient_jet G rn zn).fun_mul U.matter
    have C:=(normal_coefficient_jet G zn).fun_mul U.normal
    have j:HasDerivAt (fun t=>(canonicalCurve d s Z p b γ lam u t).P) _ r:=(A.fun_add B).fun_add C
    apply j.congr_deriv
    dsimp only [canAdd,canonicalCoefficientJet,canonical]
    ring
  · simpa only [canonicalCoefficientJet,canAdd,canonical,canonicalCurve,zero_add] using U.normal.const_mul (2*γ)

#print axioms canonical_actual_jet
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
