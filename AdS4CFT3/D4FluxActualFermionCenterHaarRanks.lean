import AdS4CFT3.D4FluxActualFermionCenterTransverseNatRank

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
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTmap TTmap_inj TTrank_exact TTlayer sphereHaar_coords)
open D4FluxActualPositiveTransverseHaarRank (componentField componentField_apply positiveTTmap positiveTTmap_inj transverseLayer true_transverse_Haar_rank)
open D4FluxActualVectorSpinFiniteSource (transverseSource vectorSource assemble assembled_homogeneity recover_component)
open D4FluxActualTransverseRankFromScalarFischer (actual_Haar_transverse_rank)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxActualFermionLevelArithmetic (ordinaryPolynomial transversePolynomial)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxRealSpherePolynomialDensity (evalPoly)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

theorem transverse_center_rank (b:Bool) (p:ℕ) (m:ℤ) (s:Bool) (hp:0<p):
    (Module.finrank ℂ (centralTransverse b p m s):ℚ)=
      if (2:ℤ)∣(p:ℤ)+chiralityBit b+1+(if s then 1 else 0)-m then transversePolynomial p else 0:=by
  cases s
  · simp only [Bool.false_eq_true,if_false,add_zero]
    change (Module.finrank ℂ (negCenter b p m):ℚ)=_
    by_cases H:(2:ℤ)∣(p:ℤ)+chiralityBit b+1-m
    · rw [show negCenter b p m=TTlayer b p from if_pos H,if_pos H,actual_Haar_transverse_rank b p hp]
    · rw [show negCenter b p m=⊥ from if_neg H,if_neg H,finrank_bot,Nat.cast_zero]
  · simp only [if_true]
    rw [show (p:ℤ)+chiralityBit b+1+1-m=(p:ℤ)+chiralityBit b+2-m by ring]
    change (Module.finrank ℂ (posCenter b p m):ℚ)=_
    by_cases H:(2:ℤ)∣(p:ℤ)+chiralityBit b+2-m
    · rw [show posCenter b p m=LinearMap.range (positiveTTmap b p) from if_pos H,if_pos H]
      exact true_transverse_Haar_rank b p true hp
    · rw [show posCenter b p m=⊥ from if_neg H,if_neg H,finrank_bot,Nat.cast_zero]
end D4FluxActualFermionCenterHaarRanks
#print axioms AdS4CFT3.D4FluxActualFermionCenterHaarRanks.transverse_center_rank
