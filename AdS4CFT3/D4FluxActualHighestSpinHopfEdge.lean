import AdS4CFT3.D4FluxActualPureFockSupportSelection
import AdS4CFT3.D4FluxActualSpinDeckProjection
import AdS4CFT3.D4FluxActualPureHopfPolynomialExpansion

/-! # Actual maximal positive Hopf spinor edge and its scalar parent

At polynomial degree n, the total scalar-plus-Fock Hopf charge
is at most n+2. Equality forces all nonzero coefficients to have
the completely occupied even-Weyl ket and purely positive-plane
scalar exponents. For this occupation ket the positive-plane
Clifford generators vanish, so the true Cartesian Dirac operator
annihilates the entire maximal-charge space, not merely selected
examples. The exact linear lift is multiplication of scalar
highest-Hopf polynomials by the one actual constant Fock ket.

No representation-table identification or interacting SUSY result
is used: this is the geometric extremal linear angular map.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestSpinHopfEdge
open D4FluxActualPureFockDiracSelection (ketField enabled)
open D4FluxActualPureFockSupportSelection (annihilationSupported actual_support_selection)
open D4FluxActualSpinDeckProjection (toCart_hom)
open D4FluxActualSpinDeckDiracCovariance (lift_agrees)
open D4FluxActualSpinNullCharacter (toCart toNull cart_null null_cart)
open D4FluxActualScalarSpinChargeCoupling (charged)
open D4FluxActualFermionCentralCharacter (character fockWeight)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxActualNullCoframeTransform (positive plane evenAxis oddAxis axis_cases)
open D4FluxActualScalarNullBidegreeCount (split degree_split weight_split)
open D4FluxActualPureHopfPolynomialExpansion (pure_bidegree)
open D4FluxActualScalarChargeCubicDictionary (WeightSupport)
open D4FluxRaritaActualEulerHomogeneity (actual_hom_iff)
open D4FluxRaritaHopfPolynomialDirac (liftSubst)
open D4FluxRaritaActualPolynomialOps (P F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis D)
open D4FluxRaritaPolynomialGrades (hom mono)
open D4FluxEightCliffordChiralRealization (Ket)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

def topKet:Ket:=7

theorem fock_upper : ∀(b:Bool)(s:Ket),fockWeight b s≤2:=by decide
theorem top_iff : ∀(b:Bool)(s:Ket),fockWeight b s=2↔b=false∧s=topKet:=by decide
theorem top_enabled : ∀i:Axis,enabled false topKet i=true↔positive i=false:=by decide

theorem polynomial_upper (e:Axis→₀ℕ):polynomialWeight e≤(e.degree:ℤ):=by
  rw [weight_split,degree_split]
  push_cast
  omega

theorem equality_forces_top {n:ℕ} {b:Bool} {s:Ket} {e:Axis→₀ℕ}
    (H:e.degree=n) (Q:character b s e=(n:ℤ)+2):
    b=false∧s=topKet∧polynomialWeight e=n:=by
  have W:=polynomial_upper e
  have T:=fock_upper b s
  unfold character at Q
  rw [H] at W
  have E:fockWeight b s=2:=by omega
  exact ⟨((top_iff b s).mp E).1,((top_iff b s).mp E).2,by omega⟩

theorem pure_annihilation {n:ℕ} {f:P} (hf:f.IsHomogeneous n)
    (h:WeightSupport n f):annihilationSupported false topKet f:=by
  intro e he i hi
  have V:e.degree=n:=by rw [Finsupp.degree_eq_weight_one];exact hf he
  have H:=(pure_bidegree e V (h e he)).2
  have E:=axis_cases i
  have I:positive i=false:=(top_enabled i).mp hi
  simp [I] at E
  have Z:=congrArg (fun x:Fin 4→₀ℕ=>x (plane i)) H
  simpa [split,E] using Z

theorem highest_null_factorization {n:ℕ} {w:F}
    (h:hom actual (n:ℂ) w) (q:charged ((n:ℤ)+2) w):
    w=ketField false topKet (w false topKet)∧WeightSupport n (w false topKet):=by
  have H:∀c s e,(w c s).coeff e≠0→c=false∧s=topKet∧polynomialWeight e=n:=by
    intro c s e he
    apply equality_forces_top ?_ (q c s e he)
    rw [Finsupp.degree_eq_weight_one]
    exact (actual_hom_iff _ _).mp h c s he
  refine ⟨?_,fun e he=>(H false topKet e he).2.2⟩
  funext c s
  by_cases E:c=false∧s=topKet
  · obtain ⟨rfl,rfl⟩:=E
    simp [ketField]
  · have Z:w c s=0:=by
      ext e
      by_contra N
      have Z:(w c s).coeff e≠0:=by simpa using N
      have T:=H c s e Z
      exact E ⟨T.1,T.2.1⟩
    rw [ketField,if_neg E,Z]

/-- A maximally charged homogeneous Cartesian spinor must already
    lie in the ordinary monogenic branch. -/
theorem highest_edge_is_monogenic {n:ℕ} {w:F} (h:hom actual (n:ℂ) w)
    (q:charged ((n:ℤ)+2) (toNull w)):D actual w=0:=by
  have N:hom actual (n:ℂ) (toNull w):=
    D4FluxActualSpinDeckProjection.toNull_hom h
  have T:=highest_null_factorization N q
  let f:P:=toNull w false topKet
  have H:f.IsHomogeneous n:=(actual_hom_iff _ _).mp N false topKet
  have Q:WeightSupport n f:=T.2
  have E:liftSubst (ketField false topKet f)=w:=by
    rw [←T.1,lift_agrees,cart_null]
  rw [←E]
  exact (actual_support_selection false topKet f).mpr (pure_annihilation H Q)

theorem highest_lift_charge {n:ℕ} {f:P} (h:WeightSupport n f):
    charged ((n:ℤ)+2) (ketField false topKet f):=by
  intro b s e he
  by_cases E:b=false∧s=topKet
  · obtain ⟨rfl,rfl⟩:=E
    have W:f.coeff e≠0:=by simpa [ketField] using he
    unfold character
    rw [h e W,(top_iff false topKet).mpr ⟨rfl,rfl⟩]
  · simp [ketField,E] at he

theorem highest_lift (n:ℕ) {f:P} (hf:f.IsHomogeneous n) (hq:WeightSupport n f):
    mono actual (n:ℂ) (liftSubst (ketField false topKet f))∧
      charged ((n:ℤ)+2) (toNull (liftSubst (ketField false topKet f))):=by
  have N:hom actual (n:ℂ) (ketField false topKet f):=by
    apply (actual_hom_iff _ _).mpr
    intro c s
    by_cases E:c=false∧s=topKet
    · simpa [ketField,E] using hf
    · simpa only [ketField,if_neg E] using (isHomogeneous_zero (σ:=Axis) (R:=ℂ) n)
  refine ⟨⟨?_,(actual_support_selection false topKet f).mpr (pure_annihilation hf hq)⟩,?_⟩
  · rw [lift_agrees]
    exact toCart_hom N
  · rw [lift_agrees,null_cart]
    exact highest_lift_charge hq

theorem exact_highest_scalar_parent {n:ℕ} {w:F} (H:hom actual (n:ℂ) w)
    (Q:charged ((n:ℤ)+2) (toNull w)):
    ∃!f:P,f.IsHomogeneous n∧WeightSupport n f∧
      liftSubst (ketField false topKet f)=w:=by
  have HN:=D4FluxActualSpinDeckProjection.toNull_hom H
  have T:=highest_null_factorization HN Q
  let f:P:=toNull w false topKet
  refine ⟨f,⟨(actual_hom_iff _ _).mp HN false topKet,T.2,?_⟩,?_⟩
  · rw [←T.1,lift_agrees,cart_null]
  · intro g hg
    have E:=congrArg toNull hg.2.2
    rw [lift_agrees,null_cart] at E
    have C:=congrFun (congrFun E false) topKet
    simpa [ketField,f] using C

end AdS4CFT3.D4FluxActualHighestSpinHopfEdge
#print axioms AdS4CFT3.D4FluxActualHighestSpinHopfEdge.exact_highest_scalar_parent
#print axioms AdS4CFT3.D4FluxActualHighestSpinHopfEdge.highest_edge_is_monogenic
