import AdS4CFT3.D4FluxActualHolomorphicPureFockFischerNorm
import AdS4CFT3.D4FluxActualPureFockHaarSelection

/-! # Genuine signed lens Haar branch normalization for complex pure-ket modes

Transport the polarization-specific complex Fischer norms to the
actual signed ordinary lens Haar representatives, not merely
component functions. The holomorphic scalar is a true homogeneous
harmonic and its actual constant ket polarization belongs to the
real harmonic-spinor family. The geometric cyclic selection is
exactly the scalar degree plus the true Fock weight. The existing
actual restricted Fischer maps therefore give the matching
positive and negative ordinary physical Haar images at every k.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicFockPhysicalFischer
open D4FluxActualHolomorphicPureFockFischerNorm (pol whole positive negative ratio actual_positive_field exact_complex_split)
open D4FluxActualPureFockDiracSelection (ketField)
open D4FluxActualPureFockHaarSelection (pure_deck_iff)
open D4FluxActualPureHopfPolynomialExpansion (pure_transform_monomial)
open D4FluxActualHolomorphicModesHarmonic (genuine_scalar_harmonic)
open D4FluxActualScalarNullBidegreeCount (split degree_split weight_split)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualIndependentComplexPhaseWeights (mode)
open D4FluxActualSpinDeckDiracCovariance (substitution_agrees)
open D4FluxActualScalarSpinHarmonicCoupling (Spin polarize polarize_apply scalar_spin_harmonic constant_chiral)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem)
open D4FluxActualSpinHarmonicDeckRank (harmonicDeck harmonicDeck_mem selectedField)
open D4FluxActualMonogenicDeckFischerRank (upperProject lowerProject)
open D4FluxActualOrdinaryRankFromScalarFischer (lowerMap upperMap)
open D4FluxActualOrdinaryHaarRankFromFischer (WeylHilbert continuousHaar continuousHaar_coords positive_rep_is_slash)
open D4FluxActualOrdinaryHaarDeckRank (positiveDeckRep negativeDeckRep inclusion)
open D4FluxActualRealScalarSpinGradientNorm (Field fieldPair)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxRaritaHopfPolynomialDirac (lift_apply)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D slash)
open D4FluxEightCliffordChiralRealization (Ket)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereRotationalGreen (pair)
open MvPolynomial
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

abbrev Ex:=Axis→₀ℕ

theorem actual_pol_harmonic (b:Bool) (s:Ket) (e:Ex) (H:(split e).2=0):
    pol b s e∈HS b e.degree:=by
  have N:(split e).1.degree=e.degree:=by rw [degree_split e,H];simp
  have M:D4FluxRaritaHopfPolynomialCoordinates.substitute (monomial e (1:ℂ))=
      mode true (split e).1:=by
    rw [substitution_agrees,pure_transform_monomial e 1 H,one_smul]
  let η:Spin:=fun c t=>if c=b∧t=s then 1 else 0
  have E:pol b s e=polarize η (mode true (split e).1):=by
    funext c t
    rw [pol,lift_apply,polarize_apply]
    by_cases K:c=b∧t=s
    · simp [ketField,K,η,M]
    · simp [ketField,K,η]
  have U:=genuine_scalar_harmonic true (split e).1
  rw [N] at U
  rw [E,HS_mem]
  exact ⟨scalar_spin_harmonic U η,constant_chiral b η _ (by intro c C t;simp [η,C])⟩

theorem actual_pol_deck (b:Bool) (s:Ket) (e:Ex) (H:(split e).2=0)
    {k:ℕ} (hk:0<k) (m:ℤ):
    selectedField k m (pol b s e)↔(k:ℤ)∣(e.degree:ℤ)+fockWeight b s-m:=by
  rw [pol,pure_deck_iff b s hk]
  have Q:polynomialWeight e=e.degree:=by rw [weight_split,degree_split e,H];simp
  constructor
  · intro h
    have E:=h e (by simp [coeff_monomial])
    simpa only [Q] using E
  · intro h d E
    have K:d=e:=by
      by_contra N
      simp [coeff_monomial,N,Ne.symm N] at E
    subst d
    simpa only [Q] using h

def harmonicSource (b:Bool) (s:Ket) (e:Ex) (n k:ℕ) (hk:0<k) (m:ℤ)
    (H:(split e).2=0) (N:e.degree=n+1) (Q:(k:ℤ)∣(e.degree:ℤ)+fockWeight b s-m):
    harmonicDeck b (n+1) k m:=by
  refine ⟨pol b s e,(harmonicDeck_mem b (n+1) k m _).mpr ⟨?_,(actual_pol_deck b s e H hk m).mpr Q⟩⟩
  rw [←N]
  exact actual_pol_harmonic b s e H

theorem continuousHaar_pair (v w:Field):
    inner ℂ (continuousHaar v) (continuousHaar w)=fieldPair v w:=by
  rw [PiLp.inner_apply]
  unfold fieldPair
  apply Finset.sum_congr rfl
  intro t _
  change inner ℂ ((PiLp.continuousLinearEquiv 2 ℂ _ (continuousHaar v)) t)
    ((PiLp.continuousLinearEquiv 2 ℂ _ (continuousHaar w)) t)=_
  rw [continuousHaar_coords,continuousHaar_coords]
  rfl

theorem actual_positive_rep (b:Bool) (s:Ket) (e:Ex) (n k:ℕ)
    (hk:0<k) (m:ℤ) (H:(split e).2=0) (N:e.degree=n+1)
    (Q:(k:ℤ)∣(e.degree:ℤ)+fockWeight b s-m):
    positiveDeckRep b n k m (lowerProject b n k hk m (harmonicSource b s e n k hk m H N Q))=
      continuousHaar (positive b s e n):=by
  change D4FluxActualOrdinaryHaarRankFromFischer.positiveRep b n
    (inclusion (!b) n k m (lowerProject b n k hk m (harmonicSource b s e n k hk m H N Q)))=_
  rw [positive_rep_is_slash,actual_positive_field]
  rfl

theorem actual_negative_rep (b:Bool) (s:Ket) (e:Ex) (n k:ℕ)
    (hk:0<k) (m:ℤ) (H:(split e).2=0) (N:e.degree=n+1)
    (Q:(k:ℤ)∣(e.degree:ℤ)+fockWeight b s-m):
    negativeDeckRep b (n+1) k m (upperProject b n k hk m (harmonicSource b s e n k hk m H N Q))=
      continuousHaar (negative b s e n):=by
  change continuousHaar (evaluated b (upperMap n (pol b s e)))=_
  congr 1
  funext t
  rw [negative,Pi.sub_apply,actual_positive_field]
  change evalPoly ((pol b s e-slash actual ((8+2*(n:ℂ))⁻¹ • D actual (pol b s e))) b t)=_
  rw [Pi.sub_apply,Pi.sub_apply,map_sub]
  rfl

theorem genuine_lens_split_norm (b:Bool) (s:Ket) (e:Ex) (n k:ℕ)
    (hk:0<k) (m:ℤ) (H:(split e).2=0) (N:e.degree=n+1)
    (Q:(k:ℤ)∣(e.degree:ℤ)+fockWeight b s-m):
    let z:=harmonicSource b s e n k hk m H N Q
    let v:=positiveDeckRep b n k m (lowerProject b n k hk m z)
    let u:=negativeDeckRep b (n+1) k m (upperProject b n k hk m z)
    let f:=continuousHaar (whole b s e)
    inner ℂ v v=ratio b s e*inner ℂ f f∧
    inner ℂ u u=(1-ratio b s e)*inner ℂ f f∧inner ℂ u v=0:=by
  dsimp only
  rw [actual_positive_rep b s e n k hk m H N Q,actual_negative_rep b s e n k hk m H N Q]
  simp only [continuousHaar_pair]
  have T:=exact_complex_split b s e n H N
  exact ⟨T.2.1,T.1,T.2.2⟩

end AdS4CFT3.D4FluxActualHolomorphicFockPhysicalFischer
#print axioms AdS4CFT3.D4FluxActualHolomorphicFockPhysicalFischer.genuine_lens_split_norm
