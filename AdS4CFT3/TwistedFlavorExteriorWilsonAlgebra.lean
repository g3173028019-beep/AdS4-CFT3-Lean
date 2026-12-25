import AdS4CFT3.TwistedFlavorExteriorWilsonSpectrum
import Mathlib.RingTheory.Ideal.Quotient.Operations
/-! # The localized exterior-Wilson algebra on all physical regular Bethe vacua
A finite rank and level give a finite genuine Weyl support. Products
of *actual* exterior Wilson characters at the two nodes realize all
orthogonal point projectors there. No list of roots, arbitrary-rank
closed formula, or common phase for their weights is assumed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
open Complex Finset Set Abelian Physical
abbrev Insertion (N:ℕ):=MvPolynomial (Cartan (N+1)) ℂ

def evaluation {N k:ℕ}{τ:ℂ}{Y:Four}:Insertion N→+*(Orbit N k τ Y→ℂ):=
  RingHom.pi (fun q=>MvPolynomial.eval (coordinates q))
theorem actual_evaluation {N k:ℕ}{τ:ℂ}{Y:Four}(P:Insertion N)(q:Orbit N k τ Y):
    evaluation P q=MvPolynomial.eval (exteriorAt (rep q)) P:=rfl
theorem generator_is_wilson {N k:ℕ}{τ:ℂ}{Y:Four}(i:Cartan (N+1))(q:Orbit N k τ Y):
    evaluation (MvPolynomial.X i) q=exteriorAt (rep q) i:=by rw [actual_evaluation,MvPolynomial.eval_X]

theorem separating_index {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0){p q:Orbit N k τ Y}(ne:p≠q):
    ∃i:Cartan (N+1),coordinates p i≠coordinates q i:=by
  by_contra! e;exact ne (actual_characters_separate hk yn (funext e))
def index {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0){p q:Orbit N k τ Y}(ne:p≠q):Cartan (N+1):=
  (separating_index hk yn ne).choose

def linearTest {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(p q:Orbit N k τ Y):Insertion N:=
  if ne:p=q then 1 else
    let i:=index hk yn ne
    MvPolynomial.C ((coordinates p i-coordinates q i)⁻¹)*(MvPolynomial.X i-MvPolynomial.C (coordinates q i))

theorem test_at_target {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(p q:Orbit N k τ Y):
    evaluation (linearTest hk yn p q) p=1:=by
  by_cases ne:p=q
  · simp only [linearTest,dif_pos ne,map_one,Pi.one_apply]
  · let i:=index hk yn ne
    have diff:coordinates p i≠coordinates q i:=(separating_index hk yn ne).choose_spec
    change MvPolynomial.eval (coordinates p) (linearTest hk yn p q)=_
    rw [linearTest,dif_neg ne]
    simp only [map_mul,map_sub,MvPolynomial.eval_C,MvPolynomial.eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr diff)
theorem test_at_other {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0){p q:Orbit N k τ Y}(ne:p≠q):
    evaluation (linearTest hk yn p q) q=0:=by
  change MvPolynomial.eval (coordinates q) (linearTest hk yn p q)=_
  rw [linearTest,dif_neg ne];simp

def projector {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(p:Orbit N k τ Y):Insertion N:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  exact ∏q:Orbit N k τ Y,linearTest hk yn p q

theorem point_projector {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(p q:Orbit N k τ Y):
    evaluation (projector hk yn p) q=if q=p then 1 else 0:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  unfold projector
  rw [map_prod,Finset.prod_apply]
  by_cases e:q=p
  · subst q;simp only [test_at_target,prod_const_one,ite_true]
  · rw [if_neg e];exact prod_eq_zero (mem_univ q) (test_at_other hk yn (Ne.symm e))

def observablePolynomial {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(f:Orbit N k τ Y→ℂ):Insertion N:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  exact ∑q:Orbit N k τ Y,MvPolynomial.C (f q)*projector hk yn q

theorem every_localized_observable {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(f:Orbit N k τ Y→ℂ):
    evaluation (observablePolynomial hk yn f)=f:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  funext q;unfold observablePolynomial
  rw [map_sum,Finset.sum_apply]
  have term(p:Orbit N k τ Y):evaluation (MvPolynomial.C (f p)*projector hk yn p) q=
      if q=p then f p else 0:=by
    rw [map_mul,Pi.mul_apply,point_projector]
    change MvPolynomial.eval (coordinates q) (MvPolynomial.C (f p))*(if q=p then 1 else 0)=_
    rw [MvPolynomial.eval_C];split_ifs <;>ring
  simp only [term];simp

theorem evaluation_onto {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    Function.Surjective (evaluation (N:=N) (k:=k) (τ:=τ) (Y:=Y)):=
  fun f=>⟨observablePolynomial hk yn f,every_localized_observable hk yn f⟩
def vanishingIdeal (N k:ℕ)(τ:ℂ)(Y:Four):Ideal (Insertion N):=RingHom.ker (@evaluation N k τ Y)

theorem actual_vanishing_ideal {N k:ℕ}{τ:ℂ}{Y:Four}(P:Insertion N):
    P∈vanishingIdeal N k τ Y ↔ ∀q:Orbit N k τ Y,MvPolynomial.eval (exteriorAt (rep q)) P=0:=by
  change P∈RingHom.ker (@evaluation N k τ Y) ↔ _
  rw [RingHom.mem_ker];exact funext_iff

/-- The quotient is the entire algebra of functions on the actual
active Weyl vacua. Empty support gives the zero ring on both sides. -/
def localized_wilson_equivalence {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0):
    (Insertion N ⧸ vanishingIdeal N k τ Y)≃+*(Orbit N k τ Y→ℂ):=
  RingHom.quotientKerEquivOfSurjective (f:=@evaluation N k τ Y) (evaluation_onto hk yn)

#print axioms point_projector
#print axioms every_localized_observable
#print axioms localized_wilson_equivalence
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
