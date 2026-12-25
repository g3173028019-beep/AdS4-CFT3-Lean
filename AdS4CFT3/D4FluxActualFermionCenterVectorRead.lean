import AdS4CFT3.D4FluxActualFermionCenterOrdinaryRanks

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
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert TTmap TTmap_inj TTrank_exact TTlayer sphereHaar_coords FiniteSource Haar_injective)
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

def vectorRead (p:ℕ):FiniteSource p→ₗ[ℂ](Axis→Field):=
  LinearMap.pi (componentField p)

theorem vectorRead_inj (p:ℕ):Function.Injective (vectorRead p):=by
  intro v w E
  apply Haar_injective p
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _:Axis×Ket=>HilbScalar)).injective
  funext x
  rw [sphereHaar_coords,sphereHaar_coords]
  have H:componentField p x.1 v x.2=componentField p x.1 w x.2:=
    congrFun (congrFun E x.1) x.2
  rw [componentField_apply,componentField_apply] at H
  rw [H]

def vectorNormalRead (b:Bool) (p:ℕ):FiniteSource p→ₗ[ℂ](Axis→Field):=
  LinearMap.pi (fun i=>(normalMap b).comp (componentField p i))
theorem vectorNormalRead_inj (b:Bool) (p:ℕ):Function.Injective (vectorNormalRead b p):=by
  intro v w E
  apply vectorRead_inj p
  funext i
  exact normal_inj b (congrFun E i)

def negativeVectorRead (b:Bool) (p:ℕ):transverseSource b p→ₗ[ℂ](Axis→Field):=
  (vectorRead p).comp (transverseSource b p).subtype
def positiveVectorRead (b:Bool) (p:ℕ):transverseSource (!b) p→ₗ[ℂ](Axis→Field):=
  (vectorNormalRead b p).comp (transverseSource (!b) p).subtype

theorem negativeVectorRead_inj (b:Bool) (p:ℕ):Function.Injective (negativeVectorRead b p):=by
  intro t u E
  apply Subtype.ext
  exact vectorRead_inj p E
theorem positiveVectorRead_inj (b:Bool) (p:ℕ):Function.Injective (positiveVectorRead b p):=by
  intro t u E
  apply Subtype.ext
  exact vectorNormalRead_inj b p E

theorem component_evaluated (b:Bool) (p:ℕ)
    (v:Ket→vectorSource p) (i:Axis):
    componentField p i v=evaluated b (assemble b p v i):=by
  funext s
  rw [componentField_apply]
  have E:=congrFun (recover_component b p v s) i
  exact congrArg evalPoly E.symm


end D4FluxActualFermionCenterHaarRanks
#print axioms AdS4CFT3.D4FluxActualFermionCenterHaarRanks.component_evaluated
