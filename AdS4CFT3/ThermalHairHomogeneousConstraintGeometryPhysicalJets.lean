import AdS4CFT3.ThermalHairHomogeneousConstraintGeometryTipForceBalance
import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylPackets

/-!
# Physical jets and nondegenerate angular chart from genuine background equations

Positive nonextremal geometry has positive enthalpy
relative to the horizon and hence positive ell for
every positive angular harmonic. The true Einstein–KG
constraint geometry supplies all flux background
rows, the velocity denominator and smoothness jets
without assuming a separate PhysicalJets packet.
This is the needed noncircular geometric step of
constructing a WeylBackground for the original real
static family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency

theorem physical_jets_from_constraint_geometry
    {P:PhysicalWeylProblem} (gp:0<P.g) (lp:0<P.lam)
    (G:ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    PhysicalJets (lam:=(P.lam:ℂ)) P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) P.g∧
      (∀r>P.R,ell r (P.d r) (P.s r) (P.Z r) P.lam≠0)∧
      ∀r>P.R,0<ellR r (P.d r) (P.s r) (P.Z r) P.lam:=by
  have pos:=StaticFrequency.true_exterior_enthalpy_redshift_positive T G
  have totalNonzero(r:ℝ)(hr:P.R<r):
      total r (realLift P.d r) (realLift P.s r) (realLift P.Z r)
        (realLift P.p r) P.g P.lam≠0:=by
    have h:=pos.2.2 P.lam lp r hr
    have j:0≤2*P.g*r^2*(P.p r)^2*P.s r:=by
      have sp:=T.speed r hr
      positivity
    have K:=Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg h j).ne'
    push_cast at K
    exact K
  have angularNonzero(r:ℝ)(hr:P.R<r):
      ell r (P.d r) (P.s r) (P.Z r) P.lam≠0:=by
    have K:=Complex.ofReal_ne_zero.mpr (pos.2.2 P.lam lp r hr).ne'
    push_cast at K
    exact K
  exact ⟨⟨G.background_rows,G.speed,G.gradient,totalNonzero⟩,angularNonzero,
    fun r hr=>pos.2.2 P.lam lp r hr⟩

#print axioms physical_jets_from_constraint_geometry
end AdS4CFT3.Scalar.Thermal.Homogeneous
