import AdS4CFT3.M2CherednikDunklNormalJet
import AdS4CFT3.M2DunklFiniteFlatness
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Finsupp.LSum
/-! # Polynomial normal words in the actual finite-N Cherednik image
A normal form is a finitely supported family of position polynomials
indexed by a commuting momentum multiindex and a Weyl permutation.
The word acts as f(x) D^β w, with w acting on the test wave first.
No PBW or faithfulness hypothesis is built into the definition. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (D relabel)
variable {N:ℕ}
abbrev Exponent (N:ℕ):=Fin N→₀ℕ
abbrev Label (N:ℕ):=Group N×Exponent N
abbrev Coefficients (N:ℕ):=Label N→₀State N
def colorList (b:Exponent N):List (Fin N):=b.toMultiset.toList
def exponentOf (l:List (Fin N)):Exponent N:=(l:Multiset (Fin N)).toFinsupp
def height (b:Exponent N):ℕ:=(colorList b).length
def posOp (f:State N):Op N:=LinearMap.mulLeft ℂ f
def permOp (g:Group N):Op N:=(relabel g).toLinearMap

theorem mult_colors (l r:List (Fin N))(c:ℂ):momenta c (l++r)=momenta c l*momenta c r:=by
  induction l with
  | nil=>simp [momenta]
  | cons i l ih=>simp only [List.cons_append,momenta,ih,mul_assoc]

theorem reorder_colors {l r:List (Fin N)}(c:ℂ)(h:l.Perm r):momenta c l=momenta c r:=by
  induction h with
  | nil=>rfl
  | cons i h ih=>simp only [momenta,ih]
  | swap i j t=>
    have same:D c i*D c j=D c j*D c i:=
      sub_eq_zero.mp (M2DunklFinite.all_dunkl_commute c i j)
    simp only [momenta,←mul_assoc];rw [same]
  | trans h₁ h₂ e₁ e₂=>exact e₁.trans e₂

theorem exponent_nil : exponentOf ([]:List (Fin N))=0:=by simp [exponentOf]
theorem exponent_cons (i:Fin N)(l:List (Fin N)):
    exponentOf (i::l)=Finsupp.single i 1+exponentOf l:=by
  change Multiset.toFinsupp ({i}+(l:Multiset (Fin N)))=_
  rw [map_add,Multiset.toFinsupp_singleton];rfl

theorem read_exponent (b:Exponent N):exponentOf (colorList b)=b:=by
  simp [colorList,exponentOf]

theorem canonical_reorders (l:List (Fin N)):(colorList (exponentOf l)).Perm l:=by
  apply Multiset.coe_eq_coe.mp
  simp [colorList,exponentOf]

theorem full_momentum_product (c:ℂ)(a b:Exponent N):
    momenta c (colorList a)*momenta c (colorList b)=momenta c (colorList (a+b)):=by
  rw [←mult_colors]
  apply reorder_colors;apply Multiset.coe_eq_coe.mp
  simp [colorList,Finsupp.toMultiset_add,←Multiset.coe_add]

theorem eval_exponent_monomial (z:ℂ)(y:Position N)(l:List (Fin N)):
    MvPolynomial.eval y (MvPolynomial.monomial (exponentOf l) z)=z*(l.map y).prod:=by
  induction l with
  | nil=>simp [exponent_nil,MvPolynomial.monomial_zero']
  | cons i l ih=>
    have head:monomial (exponentOf (i::l)) z=(X i:State N)*monomial (exponentOf l) z:=by
      rw [exponent_cons,MvPolynomial.X,monomial_mul_monomial,one_mul]
    rw [head,map_mul,MvPolynomial.eval_X,ih];simp;ring

theorem eval_multiword (b:Exponent N)(z:ℂ)(y:Position N):
    MvPolynomial.eval y (MvPolynomial.monomial b z)=z*((colorList b).map y).prod:=by
  simpa only [read_exponent] using eval_exponent_monomial z y (colorList b)

def normalTerm (c:ℂ)(a:Label N):State N→ₗ[ℂ]Op N where
  toFun f:=posOp f*momenta c (colorList a.2)*permOp a.1
  map_add' f h:=by
    apply LinearMap.ext;intro Q
    change (f+h)*_=f*_+h*_;ring
  map_smul' z f:=by
    apply LinearMap.ext;intro Q
    change (z • f)*_=z • (f*_);rw [smul_mul_assoc]

def normalAction (N:ℕ)(c:ℂ):Coefficients N→ₗ[ℂ]Op N:=Finsupp.lsum ℂ (normalTerm c)

theorem action_expanded (c:ℂ)(A:Coefficients N)(F:State N):
    normalAction N c A F=∑u∈A.support,A u*momenta c (colorList u.2) (relabel u.1 F):=by
  rw [normalAction,Finsupp.lsum_apply,Finsupp.sum,LinearMap.sum_apply];rfl

theorem one_label (c:ℂ)(u:Label N)(f:State N):
    normalAction N c (Finsupp.single u f)=normalTerm c u f:=Finsupp.lsum_single ℂ _ _ _

#print axioms full_momentum_product
#print axioms action_expanded
end AdS4CFT3.M2CherednikPBW
