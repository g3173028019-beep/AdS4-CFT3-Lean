import AdS4CFT3.D4FluxActualHaarPolynomialIntegration
import AdS4CFT3.D4FluxActualScalarChargeCubicDictionary
import AdS4CFT3.D4FluxActualScalarCubicDerivativeVertex
import AdS4CFT3.D4FluxActualRealScalarSpinGradientNorm

/-! # Exact finite polynomial scalar insertions on actual angular arrays

An angular spinor or vector/tensor-spinor polynomial field is a
finite array of genuine sphere polynomials. Give its components
their actual product Haar Hilbert norm. The scalar insertion matrix
is then the explicit finite sum of the just-proved all-degree
real Cartesian moments. This works on any actual finite component
image (including monogenic and transverse RS polynomial arrays),
not only one low-degree coordinate model. Harmonic degree and
continuous Hopf eigenconditions imply the same exact triangle,
parity and charge selection independently of the Fock/slot
weights: equal slot weights cancel in the bilinear. This is a
scalar angular multiplier, not the complete cubic Yukawa or
supergravity vertex. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorSpinAngularPolynomialVertices
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualTensorPolynomialTT (scalarHarmonic)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep)
open D4FluxActualTensorTestAdjoints (scalar_pair)
open D4FluxActualHaarPolynomialIntegration (conjugatePoly exactMoment actual_pair_as_polynomial integrate_polynomial)
open D4FluxActualScalarCubicHopfSelection (Charged actual_cubic_combined_selection)
open D4FluxActualScalarCubicDerivativeVertex (tangentDot lambda true_intrinsic_derivative_vertex)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxRealSphereAngularMeasure (HilbScalar embed)
open D4FluxRealSphereRotationalGreen (pair)
open D4FluxActualRealScalarSpinGradientNorm (fieldPair)
open D4FluxEightCliffordChiralRealization (Ket)
open scoped InnerProductSpace
abbrev Angular (I:Type*):=I→P
abbrev Physical (I:Type*) [Fintype I]:=PiLp 2 (fun _:I=>HilbScalar)
def angularRep {I:Type*} [Fintype I] (f:Angular I):Physical I:=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm (fun i=>embed (evalPoly (f i)))
theorem physical_coordinate {I:Type*} [Fintype I] (f:Angular I) (i:I):
    (PiLp.continuousLinearEquiv 2 ℂ _ (angularRep f)) i=embed (evalPoly (f i)):=by
  rw [angularRep,ContinuousLinearEquiv.apply_symm_apply]
def weighted {I:Type*} (p:P) (f:Angular I):Angular I:=fun i=>p*f i
theorem array_pair {I:Type*} [Fintype I] (f g:Angular I):
    inner ℂ (angularRep f) (angularRep g)=∑i:I,pair (evalPoly (f i)) (evalPoly (g i)):=by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl;intro i _
  change inner ℂ
    ((PiLp.continuousLinearEquiv 2 ℂ _ (angularRep f)) i)
    ((PiLp.continuousLinearEquiv 2 ℂ _ (angularRep g)) i)=_
  rw [physical_coordinate,physical_coordinate];rfl
theorem all_degree_array_insertion {I:Type*} [Fintype I] (p:P) (f g:Angular I):
    inner ℂ (angularRep g) (angularRep (weighted p f))=
      ∑i:I,(let v:=conjugatePoly (g i)*p*f i
             ∑e∈v.support,v.coeff e*exactMoment e):=by
  rw [array_pair]
  apply Finset.sum_congr rfl;intro i _
  rw [weighted,actual_pair_as_polynomial,←mul_assoc,integrate_polynomial]
/-- Full continuous angular charge q in a diagonal slot basis with
    actual internal slot weights w. The scalar weight is q-w_i. -/
def ArrayCharged {I:Type*} (w:I→ℤ) (q:ℤ) (f:Angular I):Prop:=
  ∀i,Charged (q-w i) (f i)
def ArrayHarmonic {I:Type*} (n:ℕ) (f:Angular I):Prop:=
  ∀i,scalarHarmonic n (f i)
theorem exact_selection {I:Type*} [Fintype I] {a b c:ℕ} {q r s:ℤ}
    (w:I→ℤ) {p:P} {f g:Angular I}
    (hp:scalarHarmonic a p) (hf:ArrayHarmonic b f) (hg:ArrayHarmonic c g)
    (QP:Charged q p) (QF:ArrayCharged w r f) (QG:ArrayCharged w s g)
    (H:a+b<c ∨ a+c<b ∨ b+c<a ∨ (a+b+c)%2≠0 ∨ q+r≠s):
    inner ℂ (angularRep g) (angularRep (weighted p f))=0:=by
  rw [array_pair]
  apply Finset.sum_eq_zero;intro i _
  change pair (evalPoly (g i)) (evalPoly (p*f i))=0
  rw [←scalar_pair]
  apply actual_cubic_combined_selection hp (hf i) (hg i) QP (QF i) (QG i)
  rcases H with H|H|H|H|H
  · exact Or.inl H
  · exact Or.inr (Or.inl H)
  · exact Or.inr (Or.inr (Or.inl H))
  · exact Or.inr (Or.inr (Or.inr (Or.inl H)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
theorem actual_ordinary_pair (f g:Angular Ket):
    inner ℂ (angularRep f) (angularRep g)=
      fieldPair (fun i=>evalPoly (f i)) (fun i=>evalPoly (g i)):=array_pair f g
/-- This gives the genuine scalar insertion on the actual ordinary
    spinor component-polynomial representation without introducing
    a new bilinear convention. -/
theorem actual_ordinary_insertion (p:P) (f g:Angular Ket):
    fieldPair (fun i=>evalPoly (g i)) (fun i=>evalPoly (p*f i))=
      ∑i:Ket,(let v:=conjugatePoly (g i)*p*f i
             ∑e∈v.support,v.coeff e*exactMoment e):=by
  rw [←actual_ordinary_pair]
  exact all_degree_array_insertion p f g
def derivativeInsertion {I:Type*} (p:P) (f:Angular I):Angular I:=
  fun i=>tangentDot p (f i)
theorem actual_array_derivative_vertex {I:Type*} [Fintype I] {a b c:ℕ}
    {p:P} {f g:Angular I} (hp:scalarHarmonic a p)
    (hf:ArrayHarmonic b f) (hg:ArrayHarmonic c g):
    inner ℂ (angularRep g) (angularRep (derivativeInsertion p f))=
      ((lambda a+lambda b-lambda c)/2)* inner ℂ (angularRep g) (angularRep (weighted p f)):=by
  rw [array_pair,array_pair,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  change pair (evalPoly (g i)) (evalPoly (tangentDot p (f i)))=
    ((lambda a+lambda b-lambda c)/2)*pair (evalPoly (g i)) (evalPoly (p*f i))
  rw [←scalar_pair,←scalar_pair]
  exact true_intrinsic_derivative_vertex hp (hf i) (hg i)
end AdS4CFT3.D4FluxActualTensorSpinAngularPolynomialVertices
#print axioms AdS4CFT3.D4FluxActualTensorSpinAngularPolynomialVertices.all_degree_array_insertion
#print axioms AdS4CFT3.D4FluxActualTensorSpinAngularPolynomialVertices.exact_selection
#print axioms AdS4CFT3.D4FluxActualTensorSpinAngularPolynomialVertices.actual_array_derivative_vertex
