import AdS4CFT3.ThermalHairPolarDynamicMomentumJets
import AdS4CFT3.ThermalHairPolarDynamicCanonicalInverse
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The actual finite-hair first-order flow in four canonical slots

Combining the exact inverse and four physical coordinate/momentum
jets gives a single explicit four-slot radial ordinary differential
equation for the original nonstatic Einstein–KG wave. Its coefficients
are the true frame derivative and original velocity. This ready-to-use
canonical flow is the input for constructing a deformed potential
and energy estimates; it is not a new independently imposed equation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

variable {R : ℝ} {d s Z p b mass : ℝ→ℂ} {γ lam z : ℂ}

def phaseCurve (d s Z p b : ℝ→ℂ) (γ lam z : ℂ) (w : ℝ→Cell) (r : ℝ):PhaseCell:=
  encodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)

def physicalCanonicalRHS (d s Z p b mass : ℝ→ℂ) (γ lam z : ℂ) (r : ℝ) (v : PhaseCell):PhaseCell:=
  let w:=decodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z v
  phasePack (gravVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w)
    (scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z w)
    (gravMomentumVelocity d s Z p b mass γ lam z r w)
    (scalarMomentumVelocity d s Z p b mass γ lam z r w)

theorem actual_canonical_flow (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    (S : SmoothBackground R d s Z p b) {w : ℝ→Cell} (W : OnShell R d s Z p b mass γ lam z w)
    (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0) (zn : z≠0) {r : ℝ} (hr : R<r)
    (dn : d r≠0):
    HasDerivAt (phaseCurve d s Z p b γ lam z w)
      (physicalCanonicalRHS d s Z p b mass γ lam z r (phaseCurve d s Z p b γ lam z w r)) r:=by
  have rn: (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.background.radius.trans hr).ne'
  have sn:=G.background.positiveSpeed r hr
  have tn:=G.chartTotal r hr
  have dt:=determinant_nonzero (r:=(r:ℂ)) (s:=s r) (Z:=Z r) (p:=p r) (b:=b r) dn gn ln l2 tn
  have e:=encoded_physical_inverse rn sn zn tn dt (W.hamiltonian r hr)
  unfold physicalCanonicalRHS
  change HasDerivAt (phaseCurve d s Z p b γ lam z w)
    (phasePack
      (gravVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (decodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z (phaseCurve d s Z p b γ lam z w r)))
      (scalarVelocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (decodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z (phaseCurve d s Z p b γ lam z w r)))
      (gravMomentumVelocity d s Z p b mass γ lam z r (decodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z (phaseCurve d s Z p b γ lam z w r)))
      (scalarMomentumVelocity d s Z p b mass γ lam z r (decodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z (phaseCurve d s Z p b γ lam z w r)))) r
  have eq:decodeCell r (d r) (s r) (Z r) (p r) (b r) γ lam z (phaseCurve d s Z p b γ lam z w r)=w r:=e
  rw [eq]
  obtain ⟨A,B⟩:=true_canonical_momentum_jets G S W hr
  apply hasDerivAt_pi.mpr
  intro i;fin_cases i
  · exact actual_grav_jet G W zn hr
  · exact actual_scalar_jet G W hr
  · exact A
  · exact B

theorem true_phase_form_conserved (G : PhysicalJets (lam:=lam) R d s Z p b γ)
    {w y : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) (Y : OnShell R d s Z p b mass γ lam z y)
    (zn : z≠0) {r t : ℝ} (hr : R<r) (ht : R<t):
    standardForm (phaseCurve d s Z p b γ lam z w r) (phaseCurve d s Z p b γ lam z y r)=
      standardForm (phaseCurve d s Z p b γ lam z w t) (phaseCurve d s Z p b γ lam z y t):=
  actual_canonical_pair_conserved G W Y zn hr ht

#print axioms actual_canonical_flow
#print axioms true_phase_form_conserved
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
