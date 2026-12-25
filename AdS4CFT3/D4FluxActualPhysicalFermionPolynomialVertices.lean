import AdS4CFT3.D4FluxActualTensorSpinAngularPolynomialVertices
import AdS4CFT3.D4FluxActualPositiveTransverseHaarRank

/-! # Actual scalar angular insertions on both signed physical fermion towers

The previously constructed negative ordinary and transverse field
maps are literal polynomial component evaluation. The positive
ordinary map is evaluation after the actual normal Clifford slash;
the positive transverse map is its genuine componentwise analogue.
These are identified with the array representation underlying the
all-degree exact Haar moment formula. Thus one formula for mixed
signed angular overlaps applies to actual members of all ordinary
and transverse KK spinor images, rather than only to a chosen
low-degree coordinate model. This remains the scalar angular
insertion, not a complete supersymmetric interaction vertex. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualPhysicalFermionPolynomialVertices
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open D4FluxEightCliffordChiralRealization (Ket roots phase flip)
open D4FluxActualOrdinaryRankFromScalarFischer (MS)
open D4FluxActualOrdinaryHaarRankFromFischer (WeylHilbert negativeRep positiveRep
  continuousHaar continuousHaar_coords positive_rep_is_slash)
open D4FluxActualScalarSpinNormIntertwiner (evaluated)
open D4FluxActualRealScalarSpinGradientNorm (normalLift)
open D4FluxActualVectorSpinFiniteSource (transverseSource)
open D4FluxActualAllDegreeRaritaHaarProjection (Hilbert FiniteSource sphereHaar sphereHaar_coords)
open D4FluxActualPositiveTransverseHaarRank (positiveSphereHaar positive_coords componentField componentField_apply)
open D4FluxActualTensorSpinAngularPolynomialVertices (Angular angularRep weighted all_degree_array_insertion)
open D4FluxActualHaarPolynomialIntegration (conjugatePoly exactMoment)
open D4FluxActualHaarFourthEvenMoments (eval_X)
open D4FluxRealSpherePolynomialDensity (evalPoly coord)
open scoped InnerProductSpace
inductive OrdinaryMode (b:Bool) (n:ℕ) where
  | negative : MS b n→OrdinaryMode b n
  | positive : MS (!b) n→OrdinaryMode b n
def ordinaryPoly {b:Bool} {n:ℕ}:OrdinaryMode b n→Angular Ket
  | .negative f=>fun s=>f.val b s
  | .positive f=>fun s=>(slash actual f.val) b s
def ordinaryPhysical {b:Bool} {n:ℕ}:OrdinaryMode b n→WeylHilbert
  | .negative f=>negativeRep b n f
  | .positive f=>positiveRep b n f
theorem ordinary_physical_agrees {b:Bool} {n:ℕ} (v:OrdinaryMode b n):
    ordinaryPhysical v=angularRep (ordinaryPoly v):=by
  cases v with
  | negative f=>rfl
  | positive f=>
    change positiveRep b n f=_
    rw [positive_rep_is_slash];rfl
def normalPolynomial (b:Bool) (g:Angular Ket):Angular Ket:=
  fun s=>∑i:Axis,roots (phase b i s) • (MvPolynomial.X i*g (flip i s))
theorem normal_polynomial_eval (b:Bool) (g:Angular Ket) (s:Ket):
    evalPoly (normalPolynomial b g s)=normalLift b (fun j=>evalPoly (g j)) s:=by
  simp [normalPolynomial,normalLift,map_sum,map_smul,map_mul,eval_X]
inductive RSMode (b:Bool) (n:ℕ) where
  | negative : transverseSource b n→RSMode b n
  | positive : transverseSource (!b) n→RSMode b n
def transversePoly {b:Bool} {n:ℕ}:RSMode b n→Angular (Axis×Ket)
  | .negative v=>fun x=>(v.val x.2).val x.1
  | .positive v=>fun x=>normalPolynomial b (fun s=>(v.val s).val x.1) x.2
def transversePhysical {b:Bool} {n:ℕ}:RSMode b n→Hilbert
  | .negative v=>sphereHaar n v.val
  | .positive v=>positiveSphereHaar b n v.val
theorem transverse_physical_agrees {b:Bool} {n:ℕ} (v:RSMode b n):
    transversePhysical v=angularRep (transversePoly v):=by
  apply (PiLp.continuousLinearEquiv 2 ℂ _).injective
  funext x
  rw [D4FluxActualTensorSpinAngularPolynomialVertices.physical_coordinate]
  cases v with
  | negative f=>
    change _=_
    exact sphereHaar_coords n f.val x
  | positive f=>
    change _=_
    rw [transversePhysical,positive_coords,transversePoly,normal_polynomial_eval]
    rfl
def ordinaryInsertion {b:Bool} {n:ℕ} (p:P) (v:OrdinaryMode b n):WeylHilbert:=
  angularRep (weighted p (ordinaryPoly v))
def transverseInsertion {b:Bool} {n:ℕ} (p:P) (v:RSMode b n):Hilbert:=
  angularRep (weighted p (transversePoly v))
/-- Genuine ordinary signed mode scalar multiplier for arbitrary
    homogeneous degrees, including normal-transformed branches. -/
theorem exact_ordinary_vertex {b:Bool} {n m:ℕ} (p:P)
    (u:OrdinaryMode b n) (v:OrdinaryMode b m):
    inner ℂ (ordinaryPhysical v) (ordinaryInsertion p u)=
      ∑s:Ket,(let h:=conjugatePoly (ordinaryPoly v s)*p*ordinaryPoly u s
               ∑e∈h.support,h.coeff e*exactMoment e):=by
  rw [ordinary_physical_agrees,ordinaryInsertion]
  exact all_degree_array_insertion p _ _
/-- Genuine arbitrary-degree transverse RS signed mode scalar
    multiplier in the real product Haar physical vector space. -/
theorem exact_transverse_vertex {b:Bool} {n m:ℕ} (p:P)
    (u:RSMode b n) (v:RSMode b m):
    inner ℂ (transversePhysical v) (transverseInsertion p u)=
      ∑x:Axis×Ket,(let h:=conjugatePoly (transversePoly v x)*p*transversePoly u x
                   ∑e∈h.support,h.coeff e*exactMoment e):=by
  rw [transverse_physical_agrees,transverseInsertion]
  exact all_degree_array_insertion p _ _
end AdS4CFT3.D4FluxActualPhysicalFermionPolynomialVertices
#print axioms AdS4CFT3.D4FluxActualPhysicalFermionPolynomialVertices.exact_ordinary_vertex
#print axioms AdS4CFT3.D4FluxActualPhysicalFermionPolynomialVertices.exact_transverse_vertex
