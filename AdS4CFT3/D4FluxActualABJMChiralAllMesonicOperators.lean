import AdS4CFT3.D4FluxActualABJMChiralMesonicTraceLift
import AdS4CFT3.D4FluxActualABJMChiralSignedTraceGeneration

/-! # Every rowwise-neutral classical chiral invariant has a microscopic mesonic lift

The actual signed trace recurrence generates every true
Weyl-invariant polynomial whose Cartesian monomials are
neutral on every row, not just in total. Every neutral trace
has the explicit gauge-invariant AB matrix-pair product
representative in the actual microscopic F-term quotient.
Consequently the entire rowwise-neutral protected diagonal
ring is in the image of the mesonic operator subalgebra.
This establishes a genuine nonabelian polynomial lift, not
a claim that nonzero opposite-flux row pairs are mesonic
or that diagonal restriction is injective on the full
interacting chiral ring. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralAllMesonicOperators
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorResidualRing (Row row WeylInvariant trace)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight)
open D4FluxActualABJMChiralDiagonalFtermRestriction (CriticalRing restrictChiral)
open D4FluxActualABJMChiralMesonicTraceLift (mesonOperator actual_mesonic_trace_lift)
open D4FluxActualABJMChiralSignedTraceGeneration (mesonicTraces actual_neutral_row_trace_generation row_trace_mem)
def microscopicMesons (N:ℕ):Subalgebra ℂ (CriticalRing N):=
  Algebra.adjoin ℂ {p|∃r:Row,signedWeight r=0∧p=mesonOperator N r}
theorem meson_generator_in_image (N:ℕ) (r:Row) (h:signedWeight r=0):
    trace (N:=N) r∈(microscopicMesons N).map (restrictChiral N):=by
  exact ⟨mesonOperator N r,Algebra.subset_adjoin ⟨r,h,rfl⟩,actual_mesonic_trace_lift N r h⟩
theorem exact_mesonic_image (N:ℕ):(microscopicMesons N).map (restrictChiral N)=mesonicTraces N:=by
  apply le_antisymm
  · rw [Subalgebra.map_le]
    apply Algebra.adjoin_le
    rintro p ⟨r,h,rfl⟩
    change restrictChiral N (mesonOperator N r)∈mesonicTraces N
    rw [actual_mesonic_trace_lift N r h]
    exact row_trace_mem r h
  · apply Algebra.adjoin_le
    rintro p ⟨r,h,rfl⟩
    exact meson_generator_in_image N r h
theorem universal_mesonic_polynomial_lift (p:Polys N)
    (h:∀d∈p.support,∀i:Fin N,signedWeight (row d i)=0) (W:WeylInvariant p):
    ∃F:CriticalRing N,F∈microscopicMesons N∧restrictChiral N F=p:=by
  have E:=actual_neutral_row_trace_generation p h W
  rw [←exact_mesonic_image] at E
  exact E
end AdS4CFT3.D4FluxActualABJMChiralAllMesonicOperators
#print axioms AdS4CFT3.D4FluxActualABJMChiralAllMesonicOperators.universal_mesonic_polynomial_lift
