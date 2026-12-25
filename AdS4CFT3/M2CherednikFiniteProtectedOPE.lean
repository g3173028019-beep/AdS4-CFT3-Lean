import AdS4CFT3.M2CherednikFiniteCurrentWordSpan
import AdS4CFT3.M2CherednikFiniteTracePhase
/-! # Finite source generation in the actual protected polynomial model
The previous finite classical simultaneous Higgs invariant theorem and
the true filtered operator descent combine without any additional
hypothesis. Rank can be zero, c can be singular, and the trace words
are not asserted to be independent. The physical 3d-to-1d protected
sector identification remains the stated QFT input. -/
noncomputable section
namespace AdS4CFT3.M2CherednikPBW
variable {N:ℕ}
theorem named_finite_source_generation (c:ℂ):finiteCurrentSpan N c=physicalCarrier N c:=by
  apply bounded_currents_generate_from_ring
  intro R
  change R∈M2HiggsMixedTrace.invariantRing N ↔ R∈M2HiggsMixedTrace.boundedRing N
  rw [M2HiggsMixedTrace.finite_classical_higgs_generators]
#print axioms named_finite_source_generation
end AdS4CFT3.M2CherednikPBW
