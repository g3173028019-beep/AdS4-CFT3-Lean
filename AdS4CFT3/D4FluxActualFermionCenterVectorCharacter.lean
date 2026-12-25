import AdS4CFT3.D4FluxActualFermionCenterVectorPointwise

/-! # Actual k=2 physical Haar fermion residue ranks

Apply the genuine spin/slot antipodal character to each
actual ordinary and transverse physical signed Haar
family. Negative fields evaluate a homogeneous degree-p
polynomial of output chirality b. Positive fields are
normal-slash of opposite input chirality, hence degree
p+1 in the original Cartesian coordinates. Transverse
fields have one additional ambient vector sign.

For each of these four true field images the central
physical rank is the full newly counted ordinary or
transverse angular rank if its actual character matches
the selected spin deck character m, otherwise exactly
zero. This is a physical field projection statement on
the central lens, with real-sphere and Haar injection
proved, rather than an extrapolation of a character
table or only a polynomial label parity theorem.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionCenterHaarRanks
open D4FluxActualSpinorCentralSector (central values physicalSector physical_sector_rank)
open D4FluxActualCentralSpinorSphere (centralField exact_homogeneous_field_central normal_branch_central)
open D4FluxActualFermionCentralCharacter (chiralityBit)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualRealScalarSpinGradientNorm (Field normalLift)
open D4FluxActualOrdinaryHaarRankFromFischer (WeylHilbert evaluatedMap evaluated_inj normalMap normal_inj slash_evaluation negativeRep positiveRep negative_inj positive_inj)
open D4FluxActualOrdinaryRankFromScalarFischer (MS MS_mem actual_monogenic_rank)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTmap TTmap_inj TTrank_exact TTlayer sphereHaar_coords FiniteSource)
open D4FluxActualPositiveTransverseHaarRank (componentField componentField_apply positiveTTmap positiveTTmap_inj)
open D4FluxActualVectorSpinFiniteSource (transverseSource vectorSource assemble assembled_homogeneity recover_component)
open D4FluxActualTransverseRankFromScalarFischer (actual_Haar_transverse_rank)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxActualFermionLevelArithmetic (ordinaryPolynomial transversePolynomial)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxRealSpherePolynomialDensity (evalPoly)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

theorem vector_negative_all (b:Bool) (p:ℕ) (f:FiniteSource p):
    central (I:=Axis) b true (vectorRead p f)=
      D4FluxActualFormCircleCharacter.phase ((p:ℤ)+chiralityBit b+1) (D4FluxActualFormCircleCharacter.angle 2) •
        values (I:=Axis) (vectorRead p f):=by
  funext i n s
  exact vector_negative_pointwise b p f i n s

theorem vector_positive_all (b:Bool) (p:ℕ) (f:FiniteSource p):
    central (I:=Axis) b true (vectorNormalRead b p f)=
      D4FluxActualFormCircleCharacter.phase ((p:ℤ)+chiralityBit b+2) (D4FluxActualFormCircleCharacter.angle 2) •
        values (I:=Axis) (vectorNormalRead b p f):=by
  funext i n s
  exact vector_positive_pointwise b p f i n s

theorem vector_negative_character (b:Bool) (p:ℕ) (f:transverseSource b p):
    central (I:=Axis) b true (negativeVectorRead b p f)=
      D4FluxActualFormCircleCharacter.phase ((p:ℤ)+chiralityBit b+1) (D4FluxActualFormCircleCharacter.angle 2) •
        values (I:=Axis) (negativeVectorRead b p f):=
  vector_negative_all b p f.1

theorem vector_positive_character (b:Bool) (p:ℕ) (f:transverseSource (!b) p):
    central (I:=Axis) b true (positiveVectorRead b p f)=
      D4FluxActualFormCircleCharacter.phase ((p:ℤ)+chiralityBit b+2) (D4FluxActualFormCircleCharacter.angle 2) •
        values (I:=Axis) (positiveVectorRead b p f):=
  vector_positive_all b p f.1

end D4FluxActualFermionCenterHaarRanks
#print axioms AdS4CFT3.D4FluxActualFermionCenterHaarRanks.vector_positive_character
