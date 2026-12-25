import AdS4CFT3.D4FluxActualHighestNullScalarBasis
import AdS4CFT3.D4FluxActualHighestSpinHaarEquivalence
import AdS4CFT3.D4FluxActualHolomorphicNullDerivativeNorm

/-! # Highest scalar coefficient space in true positive null coordinates

A homogeneous scalar polynomial has maximal Hopf charge precisely
when all its nonzero coefficients have no occupation in negative
null directions. The invertible genuine Cartesian transformation
identifies it with the already constructed maximal scalar Haar
coefficient source: its complex Weyl maximal-spin lift is actually
monogenic and therefore its corresponding scalar component is truly
harmonic. This gives the actual positive-null coefficient rank
without assuming the eventual vector-spinor tangency character.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestVectorSpinTangentAlgebra
open D4FluxActualHighestSpinHaarEquivalence (scalarTop scalarTop_mem scalarHaarEquiv)
open D4FluxActualHighestSpinHopfEdge (highest_lift topKet)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxActualPureFockSupportSelection (derivative_zero_iff)
open D4FluxActualHolomorphicNullDerivativeNorm (negative_exponent_zero)
open D4FluxActualPureHopfPolynomialExpansion (pure_bidegree)
open D4FluxActualScalarChargeCubicDictionary (WeightSupport exact_actual_charge exact_null_charge)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualScalarNullBidegreeCount (split eo degree_split weight_split)
open D4FluxActualNullCoframeTransform (positive evenAxis oddAxis positive_even positive_odd polynomialTransform polynomialInverse poly_left poly_right)
open D4FluxActualSpinDeckProjection (inverse_hom)
open D4FluxActualSpinDeckDiracCovariance (substitution_agrees)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem)
open D4FluxActualHarmonicSpinorFiniteSpace (HS_mem scalar_component)
open D4FluxActualTensorVectorHarmonic (H H_mem)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualPureHopfHaarSpan (exact_rank)
open D4FluxRaritaActualEulerHomogeneity (homogeneous_iff)
open D4FluxRaritaHopfPolynomialDirac (liftSubst lift_apply)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem to_scalarTop (n:ℕ) (f:nullTop n):polynomialTransform f.val∈scalarTop n:=by
  have H:=(nullTop_mem n f.val).mp f.2
  have Q:WeightSupport n f.val:=(support_iff H.1).mp H.2
  have W:=highest_lift n H.1 Q
  let v:=liftSubst (ketField false topKet f.val)
  have M:v∈MS false n:=(MS_mem _ _ _).mpr ⟨W.1,by
    intro c J s; simp [v,lift_apply,ketField,J]⟩
  have K:=scalar_component n v ((HS_mem false n v).mp M.1).1 false topKet
  have E:v false topKet=polynomialTransform f.val:=by
    simp [v,lift_apply,ketField,substitution_agrees]
  rw [E] at K
  exact (scalarTop_mem _ _).mpr ⟨K,(exact_null_charge n f.val).mpr Q⟩

theorem from_scalarTop (n:ℕ) (f:scalarTop n):polynomialInverse f.val∈nullTop n:=by
  have H:=(scalarTop_mem n f.val).mp f.2
  have T:=inverse_hom ((homogeneous_iff _ _).mp ((H_mem n _).mp H.1).1)
  exact (nullTop_mem _ _).mpr ⟨T,(support_iff T).mpr ((exact_actual_charge n f.val).mp H.2)⟩

def nullScalarEquiv (n:ℕ):nullTop n≃ₗ[ℂ]scalarTop n where
  toFun f:=⟨polynomialTransform f.val,to_scalarTop n f⟩
  invFun f:=⟨polynomialInverse f.val,from_scalarTop n f⟩
  left_inv f:=Subtype.ext (poly_left f.val)
  right_inv f:=Subtype.ext (poly_right f.val)
  map_add' f g:=Subtype.ext (map_add polynomialTransform _ _)
  map_smul' a f:=Subtype.ext (map_smul polynomialTransform _ _)


end D4FluxActualHighestVectorSpinTangentAlgebra
#print axioms AdS4CFT3.D4FluxActualHighestVectorSpinTangentAlgebra.nullScalarEquiv
