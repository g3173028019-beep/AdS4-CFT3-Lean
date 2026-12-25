import AdS4CFT3.D4FluxActualSpinContinuousSpectrumCharge
import AdS4CFT3.D4FluxActualOrdinaryHaarDeckRank
import AdS4CFT3.D4FluxActualScalarCubicHopfSelection

/-! # Actual ordinary-spinor / scalar angular cubic selection

The physical signed ordinary angular branches have actual Cartesian
polynomial representatives: degree p for the negative branch and
degree p+1 for the positive normal-slash branch. Each actual scalar
component is harmonic of that degree. The continuous total spinor
charge shifts the same-chirality component scalar charges by the
same Fock weight in input and output. Hence each component of the
true Haar scalar insertion obeys the scalar triangle, parity and
integer continuous Hopf conservation rules. Summing the actual
Fock index yields the ordinary angular selection for any two signed
branches, not just fixed mode fixtures or deck congruence.

The specified pairing is a compact angular insertion, not a claim
about the full dynamical eleven-dimensional Yukawa action.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrdinarySpinorCubicSelection
open D4FluxActualSpinContinuousSpectrumCharge (totalCharged actual_slash_charge)
open D4FluxActualOrdinaryHaarDeckRank (slash_harmonic)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem scalar_component)
open D4FluxActualTensorVectorHarmonic (H_mem)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualRealScalarSpinGradientNorm (fieldPair Field)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualScalarCubicHopfSelection (Charged actual_cubic_combined_selection)
open D4FluxActualTensorTestAdjoints (scalar_pair)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualOrdinaryHaarRankFromFischer (negativeRep positiveRep continuousHaar slash_evaluation positive_rep_is_slash)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (slash)
open D4FluxEightCliffordChiralRealization (Ket)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

def insertScalar (p:P) (w:Field):Field:=fun s=>evalPoly p*w s

def angularOverlap (b:Bool) (p:P) (u v:F):ℂ:=
  fieldPair (evaluated b v) (insertScalar p (evaluated b u))

theorem harmonic_component {b:Bool} {n:ℕ} {f:F} (h:f∈HS b n) (s:Ket):
    scalarHarmonic n (f b s):=
  (H_mem n _).mp (scalar_component n f ((HS_mem b n f).mp h).1 b s)

theorem component_charge {b:Bool} {q:ℤ} {f:F} (h:totalCharged q f) (s:Ket):
    Charged (q-fockWeight b s) (f b s):=fun t=>h t b s

theorem actual_angular_selection {b:Bool} {n l a:ℕ} {q r z:ℤ}
    {p:P} {u v:F} (hp:scalarHarmonic a p)
    (hu:u∈HS b n) (hv:v∈HS b l)
    (Qp:Charged q p) (Qu:totalCharged r u) (Qv:totalCharged z v)
    (H:a+n<l ∨ a+l<n ∨ n+l<a ∨ (a+n+l)%2≠0 ∨ q+r≠z):
    angularOverlap b p u v=0:=by
  unfold angularOverlap fieldPair
  apply Finset.sum_eq_zero
  intro s _
  change D4FluxRealSphereRotationalGreen.pair (evalPoly (v b s))
    (evalPoly p*evalPoly (u b s))=0
  rw [←map_mul,←scalar_pair]
  apply actual_cubic_combined_selection hp (harmonic_component hu s) (harmonic_component hv s)
    Qp (component_charge Qu s) (component_charge Qv s)
  omega

/-- Both signed physical ordinary branches, retaining the same
    output frame chirality after normal-sphere slash. -/
def signedCoeff (b:Bool) (n:ℕ) (sign:Bool):
    MS (if sign then !b else b) n→ₗ[ℂ] F:=
  if h:sign then
    (slash actual).comp (Submodule.subtype (MS (if sign then !b else b) n))
  else Submodule.subtype (MS (if sign then !b else b) n)

def signedDegree (n:ℕ) (sign:Bool):ℕ:=if sign then n+1 else n

theorem signed_harmonic (b:Bool) (n:ℕ) (sign:Bool)
    (u:MS (if sign then !b else b) n):
    signedCoeff b n sign u∈HS b (signedDegree n sign):=by
  cases sign
  · exact u.2.1
  · exact slash_harmonic b n u

theorem signed_charge (b:Bool) (n:ℕ) (sign:Bool) (q:ℤ)
    (u:MS (if sign then !b else b) n) (h:totalCharged q u.val):
    totalCharged q (signedCoeff b n sign u):=by
  cases sign
  · exact h
  · exact actual_slash_charge h

theorem signed_actual_selection
    {a n l:ℕ} {q r z:ℤ} (b:Bool) (signIn signOut:Bool) {p:P}
    (u:MS (if signIn then !b else b) n)
    (v:MS (if signOut then !b else b) l)
    (hp:scalarHarmonic a p) (Qp:Charged q p)
    (Qu:totalCharged r u.val) (Qv:totalCharged z v.val)
    (H:let x:=signedDegree n signIn
       let y:=signedDegree l signOut
       a+x<y ∨ a+y<x ∨ x+y<a ∨ (a+x+y)%2≠0 ∨ q+r≠z):
    angularOverlap b p (signedCoeff b n signIn u) (signedCoeff b l signOut v)=0:=
  actual_angular_selection hp (signed_harmonic b n signIn u)
    (signed_harmonic b l signOut v) Qp (signed_charge b n signIn r u Qu)
    (signed_charge b l signOut z v Qv) H

end D4FluxActualOrdinarySpinorCubicSelection
#print axioms AdS4CFT3.D4FluxActualOrdinarySpinorCubicSelection.signed_actual_selection
