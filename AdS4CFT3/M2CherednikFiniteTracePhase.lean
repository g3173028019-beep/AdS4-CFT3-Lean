import AdS4CFT3.M2CherednikActualTraceCoords
import AdS4CFT3.M2HiggsMixedTraceFiniteRank
/-! # Named bridge to the archived bounded classical Higgs generator theorem
No new physics input is needed: the source statement is literally CP47's
simultaneous invariant ring in paired particle/flavor coordinates. -/
noncomputable section
namespace AdS4CFT3.M2CherednikPBW.GeometricTrace
open MvPolynomial
variable {N:ℕ}

theorem finite_actual_phase_trace_generators (P:Phase N):
    phaseInvariant P ↔ P∈Algebra.adjoin ℂ (boundedMoments N):=by
  apply finite_phase_generators_of_classical
  intro R
  change R∈M2HiggsMixedTrace.invariantRing N ↔ R∈M2HiggsMixedTrace.boundedRing N
  rw [M2HiggsMixedTrace.finite_classical_higgs_generators]

#print axioms finite_actual_phase_trace_generators
end AdS4CFT3.M2CherednikPBW.GeometricTrace
