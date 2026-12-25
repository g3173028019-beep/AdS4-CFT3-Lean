import AdS4CFT3.M2AllRankProtectedMeasuredGramInverse
import AdS4CFT3.M2ActualProtectedSchurRank
/-!
# Actual finite-N extremal OPE coefficients in the physical Schur basis

Use the real measured localized Gram, not the classical Schur norm.
The Gram inverse of the genuine normalized three-station physical
data gives every coefficient in the chosen finite-rank protected
basis; equivalently the reconstructed operator is the actual
localized extremal product. Both the degree truncation and
nondegeneracy are already derived from this same measured sector.
-/
noncomputable section
open scoped Classical
open Finset
open AdS4CFT3.M2AllRankTraceGram
open AdS4CFT3.M2ActualProtectedSchurRank
namespace AdS4CFT3.M2AllRankMeasuredGramInverse
variable {N m n:ℕ} {I:Type*} [Fintype I]

def physicalBasisRepresentative (b:Module.Basis I ℂ (RealizedProtected N n))
    (i:I):TraceCoefficients n:=
  Classical.choose (every_realized_represented (b i))

theorem physical_basis_represented (b:Module.Basis I ℂ (RealizedProtected N n))
    (i:I):represented N (physicalBasisRepresentative b i)=b i:=
  Classical.choose_spec (every_realized_represented (b i))

def trueThreePointVector (b:Module.Basis I ℂ (RealizedProtected N (m+n)))
    (a:TraceCoefficients m) (c:TraceCoefficients n) (φ:Fin 3→ℝ):(I→ℂ):=
  fun i=>star (actualProtectedTripleLinear a c (physicalBasisRepresentative b i) N φ)

def actualOPECoordinates (b:Module.Basis I ℂ (RealizedProtected N (m+n)))
    (a:TraceCoefficients m) (c:TraceCoefficients n) (φ:Fin 3→ℝ):(I→ℂ):=
  (actualGramEquiv b).symm (trueThreePointVector b a c φ)

theorem actual_ope_coordinates (b:Module.Basis I ℂ (RealizedProtected N (m+n)))
    (a:TraceCoefficients m) (c:TraceCoefficients n) (φ:Fin 3→ℝ):
    b.equivFun (realizedProduct (represented N a) (represented N c))=
      actualOPECoordinates b a c φ:=by
  unfold actualOPECoordinates
  apply (actualGramEquiv b).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  change measuredFeaturePair (b i)
    (b.equivFun.symm (b.equivFun (realizedProduct (represented N a) (represented N c))))=
      star (actualProtectedTripleLinear a c (physicalBasisRepresentative b i) N φ)
  rw [LinearEquiv.symm_apply_apply,←realized_product_physical_OPE,
    physical_basis_represented,measured_hermitian]

theorem actual_ope_reconstruction (b:Module.Basis I ℂ (RealizedProtected N (m+n)))
    (a:TraceCoefficients m) (c:TraceCoefficients n) (φ:Fin 3→ℝ):
    (∑i:I,actualOPECoordinates b a c φ i • b i)=
      realizedProduct (represented N a) (represented N c):=by
  rw [←actual_ope_coordinates]
  exact b.sum_equivFun _

/-- The reconstruction is determined by the inverse of the physical
Gram matrix, whether or not the Schur basis happens to diagonalize it.
The three-point vector uses the physical conjugate-linear convention
on its first input, hence the conjugation. -/
theorem actual_ope_coordinate_system (b:Module.Basis I ℂ (RealizedProtected N (m+n)))
    (a:TraceCoefficients m) (c:TraceCoefficients n) (φ:Fin 3→ℝ):
    ∃!u:I→ℂ,∀i:I,
      ∑j:I,measuredFeaturePair (b i) (b j)*u j=
        star (actualProtectedTripleLinear a c (physicalBasisRepresentative b i) N φ):=
  actual_gram_inverse_unique b (trueThreePointVector b a c φ)

def actualSchurOPECoordinates (a:TraceCoefficients m) (c:TraceCoefficients n)
    (N:ℕ) (flavor:Fin 4) (φ:Fin 3→ℝ):
    D4FluxActualSingleFlavorFixedSector.Labels N (m+n)→ℂ:=
  actualOPECoordinates (actual_measured_Schur_basis N (m+n) flavor) a c φ

theorem actual_schur_ope_reconstruction (a:TraceCoefficients m) (c:TraceCoefficients n)
    (N:ℕ) (flavor:Fin 4) (φ:Fin 3→ℝ):
    (∑i,actualSchurOPECoordinates a c N flavor φ i •
        actual_measured_Schur_basis N (m+n) flavor i)=
      realizedProduct (represented N a) (represented N c):=
  actual_ope_reconstruction (actual_measured_Schur_basis N (m+n) flavor) a c φ

end AdS4CFT3.M2AllRankMeasuredGramInverse
#print axioms AdS4CFT3.M2AllRankMeasuredGramInverse.actual_ope_coordinates
#print axioms AdS4CFT3.M2AllRankMeasuredGramInverse.actual_schur_ope_reconstruction
