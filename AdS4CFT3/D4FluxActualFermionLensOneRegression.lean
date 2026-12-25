import AdS4CFT3.D4FluxActualSixFermionHaarLensCount
import AdS4CFT3.D4FluxActualAllFermionHaarCount
import AdS4CFT3.D4FluxActualTensorHopfGroup

/-! # Level-one quotient regression to all round fermionic angular ranks

The actual k=1 deck turn is an entire Hopf rotation, hence
acts trivially on every actual Cartesian scalar coefficient
and every integral Fock weight. All genuine selected
harmonic and monogenic subspaces are the full ordinary
round subspaces. The new refined actual tangency rank
formula must therefore reduce to the actual unrestricted
round transverse rank polynomial in every positive degree,
not just the checked ground fixtures.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFermionLensOneRegression
open D4FluxActualSpinHarmonicDeckRank (selectedField deckField harmonicDeck explicit_harmonic_rank)
open D4FluxActualMonogenicDeckFischerRank (monoDeck monogenicMultiplicity harmonicMultiplicity exact_monogenic_deck_rank)
open D4FluxActualCubicDeckFischerRank (cubeDeck exact_cubic_deck_rank cube_deck_finite)
open D4FluxActualTransverseDeckTangencyRank (chargedTangent chargedKernel charged_tangent_surj transverseMultiplicity exact_transverse_coefficient_rank)
open D4FluxActualSpinVectorSlotCoordinates (source_rank)
open D4FluxActualHarmonicSpinorFiniteSpace (actual_harmonic_rank_rat)
open D4FluxActualOrdinaryRankFromScalarFischer (actual_monogenic_rank)
open D4FluxActualTransverseRankFromScalarFischer (polynomial_identity)
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly)
open D4FluxActualFermionLevelArithmetic (ordinaryPolynomial transversePolynomial)
open D4FluxActualTensorHopfGroup (poly_zero poly_period)
open D4FluxActualFormCircleCharacter (phase angle phase_circle)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxRaritaActualPolynomialOps (F)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

theorem deck_one_top (m:ℤ):deckField 1 m=⊤:=by
  apply le_antisymm le_top
  intro f _
  change selectedField 1 m f
  intro c s
  have E:angle 1=2*Real.pi:=by norm_num [angle]
  rw [E,phase_circle,one_smul]
  have H:=poly_period 0 (f c s)
  rwa [zero_add,poly_zero] at H

theorem harmonic_one (b:Bool) (p:ℕ) (m:ℤ):
    (harmonicMultiplicity b p 1 m:ℚ)=8*harmonicPoly p:=by
  have H:Module.finrank ℂ (harmonicDeck b p 1 m)=harmonicMultiplicity b p 1 m:=
    explicit_harmonic_rank b p 1 (by decide) m
  rw [←H,harmonicDeck,deck_one_top,inf_top_eq,actual_harmonic_rank_rat]

theorem monogenic_one (b:Bool) (p:ℕ) (m:ℤ):
    (monogenicMultiplicity 1 m p b:ℚ)=ordinaryPolynomial p:=by
  rw [←exact_monogenic_deck_rank p b (k:=1) (by decide) m,monoDeck,deck_one_top,inf_top_eq,actual_monogenic_rank]

theorem transverse_one (b:Bool) (p:ℕ) (hp:0<p) (m:ℤ):
    (transverseMultiplicity b p 1 m:ℚ)=transversePolynomial p:=by
  letI:Module.Finite ℂ (cubeDeck b p 1 m):=cube_deck_finite b p 1 hp (by decide) m
  have E:=(chargedTangent b p 1 (by decide) m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (charged_tangent_surj b p 1 (by decide) m),finrank_top,
    source_rank b p 1 (by decide) m,exact_cubic_deck_rank b p 1 hp (by decide) m,
    exact_transverse_coefficient_rank b p 1 hp (by decide) m] at E
  have Q:=congrArg (fun n:ℕ=>(n:ℚ)) E
  push_cast at Q
  simp only [harmonic_one,monogenic_one,Nat.cast_succ,Nat.cast_sub (by omega:1≤p),Nat.cast_one] at Q
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Q
  have R:=D4FluxActualOrdinaryRankFromScalarFischer.recurrence_polynomial p
  rw [Nat.cast_succ] at R
  have S:=polynomial_identity (p:ℚ)
  linarith
end D4FluxActualFermionLensOneRegression
#print axioms AdS4CFT3.D4FluxActualFermionLensOneRegression.transverse_one
