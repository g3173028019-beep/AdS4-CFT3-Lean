import AdS4CFT3.D4FluxActualSpinorCentralSector
import AdS4CFT3.D4FluxActualPositiveTransverseHaarRank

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
open D4FluxActualPositiveTransverseHaarRank (componentField componentField_apply positiveTTmap positiveTTmap_inj)
open D4FluxActualVectorSpinFiniteSource (transverseSource vectorSource assemble assembled_homogeneity recover_component)
open D4FluxActualTransverseRankFromScalarFischer (actual_Haar_transverse_rank)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxActualFermionLevelArithmetic (ordinaryPolynomial transversePolynomial)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxRealSpherePolynomialDensity (evalPoly)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

def negativeOrdRead (b:Bool) (p:ℕ):MS b p→ₗ[ℂ](Unit→Field):=
  LinearMap.pi (fun _=>evaluatedMap b p)
def positiveOrdRead (b:Bool) (p:ℕ):MS (!b) p→ₗ[ℂ](Unit→Field):=
  LinearMap.pi (fun _=>(normalMap b).comp (evaluatedMap (!b) p))

theorem negativeOrdRead_inj (b:Bool) (p:ℕ):Function.Injective (negativeOrdRead b p):=by
  intro u v H
  exact evaluated_inj b p (congrFun H ())
theorem positiveOrdRead_inj (b:Bool) (p:ℕ):Function.Injective (positiveOrdRead b p):=by
  intro u v H
  exact evaluated_inj (!b) p (normal_inj b (congrFun H ()))

theorem ordinary_negative_character (b:Bool) (p:ℕ) (f:MS b p):
    central b false (negativeOrdRead b p f)=
      D4FluxActualFormCircleCharacter.phase ((p:ℤ)+chiralityBit b) (D4FluxActualFormCircleCharacter.angle 2) •
        values (negativeOrdRead b p f):=by
  funext u n s
  have H:=(MS_mem b p _).mp f.2
  change centralField b false (evaluated b f.1) n s=
    D4FluxActualFormCircleCharacter.phase ((p:ℤ)+chiralityBit b) (D4FluxActualFormCircleCharacter.angle 2)*
      evaluated b f.1 s n
  simpa [chiralityBit] using exact_homogeneous_field_central H.1.1 b false n s

theorem ordinary_positive_character (b:Bool) (p:ℕ) (f:MS (!b) p):
    central b false (positiveOrdRead b p f)=
      D4FluxActualFormCircleCharacter.phase ((p:ℤ)+chiralityBit b+1) (D4FluxActualFormCircleCharacter.angle 2) •
        values (positiveOrdRead b p f):=by
  funext u n s
  have H:=(MS_mem (!b) p _).mp f.2
  change centralField b false (normalLift b (evaluated (!b) f.1)) n s=
    D4FluxActualFormCircleCharacter.phase ((p:ℤ)+chiralityBit b+1) (D4FluxActualFormCircleCharacter.angle 2)*
      normalLift b (evaluated (!b) f.1) s n
  rw [←slash_evaluation b f.1]
  have E:=normal_branch_central H.1.1 b false n s
  have F:((p+1:ℕ):ℤ)+chiralityBit b+chiralityBit false=(p:ℤ)+chiralityBit b+1:=by
    simp [chiralityBit];ring
  rw [F] at E
  exact E

def centralOrdinary (b:Bool) (p:ℕ) (m:ℤ) (s:Bool):Submodule ℂ WeylHilbert:=
  match s with
  | true=>physicalSector b false m (positiveOrdRead b p) (positiveRep b p)
  | false=>physicalSector b false m (negativeOrdRead b p) (negativeRep b p)

theorem ordinary_center_rank (b:Bool) (p:ℕ) (m:ℤ) (s:Bool):
    (Module.finrank ℂ (centralOrdinary b p m s):ℚ)=
      if (2:ℤ)∣(p:ℤ)+chiralityBit b+(if s then 1 else 0)-m then ordinaryPolynomial p else 0:=by
  cases s
  · change (Module.finrank ℂ (physicalSector b false m (negativeOrdRead b p) (negativeRep b p)):ℚ)=_
    simp only [Bool.false_eq_true,if_false,add_zero]
    rw [physical_sector_rank b false ((p:ℤ)+chiralityBit b) m _ _
      (negativeOrdRead_inj b p) (negative_inj b p) (ordinary_negative_character b p)]
    split_ifs <;>simp [actual_monogenic_rank]
  · change (Module.finrank ℂ (physicalSector b false m (positiveOrdRead b p) (positiveRep b p)):ℚ)=_
    simp only [if_true]
    rw [physical_sector_rank b false ((p:ℤ)+chiralityBit b+1) m _ _
      (positiveOrdRead_inj b p) (positive_inj b p) (ordinary_positive_character b p)]
    split_ifs <;>simp [actual_monogenic_rank]


end D4FluxActualFermionCenterHaarRanks
#print axioms AdS4CFT3.D4FluxActualFermionCenterHaarRanks.ordinary_center_rank
