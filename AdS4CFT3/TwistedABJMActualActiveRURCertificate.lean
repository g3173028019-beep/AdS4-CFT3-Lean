import AdS4CFT3.TwistedABJMActualActiveSaturatedPolynomialSystem

/-! # Actual saturated-spectrum univariate algebraic certificate

A proposed rational-univariate representation is tested
by literal polynomial identities, not by assuming that a
candidate root list exhausts the spectrum. A separator s,
univariate P, and polynomial coordinate reconstruction b
must certify P(s)=0 and X_u=b_u(s) as explicit combinations
of the true saturated active Bethe equations. Conversely
substitution of b must carry every actual saturated row
and s(b)-X into the ideal (P). These finite algebraic
certificates imply a genuine bijection from all original
active quotient roots to the distinct roots of P. No
missing-orbit budget or phase-coherence premise survives.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualActivePolynomialCombination(N k:ℕ)(τ:ℂ)(Y:Flavors)
    (u:WeylBoundaryVariable N→WeylBoundaryPolynomial N):WeylBoundaryPolynomial N:=
  ∑i:WeylBoundaryVariable N,u i*actualActiveSaturatedEquations N k τ Y i

theorem actual_active_combination_vanishes(v:ActualActiveSaturatedPoint N k τ Y)
    (a:WeylBoundaryVariable N→WeylBoundaryPolynomial N):
    MvPolynomial.eval v.val (actualActivePolynomialCombination N k τ Y a)=0:=by
  unfold actualActivePolynomialCombination
  simp only [map_sum,map_mul,v.property,mul_zero,sum_const_zero]

def actualRURSubstitution (b:WeylBoundaryVariable N→ℂ[X])(F:WeylBoundaryPolynomial N):ℂ[X]:=
  MvPolynomial.eval₂ Polynomial.C b F

theorem actual_rur_substitution_eval (b:WeylBoundaryVariable N→ℂ[X])(F:WeylBoundaryPolynomial N)(t:ℂ):
    (actualRURSubstitution b F).eval t=MvPolynomial.eval (fun i=>(b i).eval t) F:=by
  unfold actualRURSubstitution
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C b F)=_
  rw [MvPolynomial.eval₂_comp_left]
  have E:(Polynomial.evalRingHom t).comp (Polynomial.C:ℂ→+* ℂ[X])=RingHom.id ℂ:=by
    ext a
    exact Polynomial.eval_C
  rw [E,MvPolynomial.eval₂_id]
  rfl

theorem actual_rur_elimination_eval(v:WeylBoundaryVariable N→ℂ)(s:WeylBoundaryPolynomial N)(p:ℂ[X]):
    MvPolynomial.eval v (p.eval₂ MvPolynomial.C s)=p.eval (MvPolynomial.eval v s):=by
  rw [Polynomial.hom_eval₂]
  have E:(MvPolynomial.eval v).comp MvPolynomial.C=RingHom.id ℂ:=by
    ext a
    exact MvPolynomial.eval_C a
  rw [E,Polynomial.eval₂_id]

structure ActualActiveRURCertificate(N k:ℕ)(τ:ℂ)(Y:Flavors)
    (p:ℂ[X])(s:WeylBoundaryPolynomial N)(b:WeylBoundaryVariable N→ℂ[X]):Prop where
  elimination : ∃a:WeylBoundaryVariable N→WeylBoundaryPolynomial N,
    actualActivePolynomialCombination N k τ Y a=p.eval₂ MvPolynomial.C s
  reconstruction : ∀i,∃a:WeylBoundaryVariable N→WeylBoundaryPolynomial N,
    actualActivePolynomialCombination N k τ Y a=MvPolynomial.X i-(b i).eval₂ MvPolynomial.C s
  rows : ∀i,p∣actualRURSubstitution b (actualActiveSaturatedEquations N k τ Y i)
  separating : p∣actualRURSubstitution b s-X

abbrev ActualRURRoot(p:ℂ[X]):= {t:ℂ//p.IsRoot t}

theorem ActualActiveRURCertificate.forward_root {p:ℂ[X]}{s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b)(v:ActualActiveSaturatedPoint N k τ Y):
    p.IsRoot (MvPolynomial.eval v.val s):=by
  obtain ⟨u,U⟩:=A.elimination
  have V:=actual_active_combination_vanishes v u
  rw [U,actual_rur_elimination_eval] at V
  exact V

theorem ActualActiveRURCertificate.forward_coordinates {p:ℂ[X]}{s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b)(v:ActualActiveSaturatedPoint N k τ Y)(i:WeylBoundaryVariable N):
    (b i).eval (MvPolynomial.eval v.val s)=v.val i:=by
  obtain ⟨u,U⟩:=A.reconstruction i
  have V:=actual_active_combination_vanishes v u
  rw [U,map_sub,MvPolynomial.eval_X,actual_rur_elimination_eval] at V
  exact (sub_eq_zero.mp V).symm

theorem ActualActiveRURCertificate.backward_rows {p:ℂ[X]}{s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b)(t:ActualRURRoot p)(i:WeylBoundaryVariable N):
    MvPolynomial.eval (fun u=>(b u).eval t.val) (actualActiveSaturatedEquations N k τ Y i)=0:=by
  rw [←actual_rur_substitution_eval]
  exact t.property.dvd (A.rows i)

theorem ActualActiveRURCertificate.backward_separator {p:ℂ[X]}{s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b)(t:ActualRURRoot p):
    MvPolynomial.eval (fun u=>(b u).eval t.val) s=t.val:=by
  have E:(actualRURSubstitution b s-X).IsRoot t.val:=t.property.dvd A.separating
  change Polynomial.eval t.val (actualRURSubstitution b s-X)=0 at E
  rw [eval_sub,actual_rur_substitution_eval,eval_X] at E
  exact sub_eq_zero.mp E

def actualActiveRUREquiv {p:ℂ[X]}{s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b):
    ActualActiveSaturatedPoint N k τ Y≃ActualRURRoot p where
  toFun v:=⟨MvPolynomial.eval v.val s,A.forward_root v⟩
  invFun t:=⟨fun u=>(b u).eval t.val,A.backward_rows t⟩
  left_inv v:=Subtype.ext (funext (A.forward_coordinates v))
  right_inv t:=Subtype.ext (A.backward_separator t)

def actualQuotientRUREquiv(ny:∀a,Y a≠0)(B:balanced Y)
    {p:ℂ[X]}{s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b):
    ActiveQuotientPoint N k τ Y≃ActualRURRoot p:=
  (actualActiveSaturatedEquiv ny B).trans (actualActiveRUREquiv A)

theorem actual_RUR_quotient_coordinate(ny:∀a,Y a≠0)(B:balanced Y)
    {p:ℂ[X]}{s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b)(t:ActualRURRoot p)(u:CoeffIndex N):
    ((actualQuotientRUREquiv ny B A).symm t).val u=(b (some u)).eval t.val:=rfl

#print axioms actualQuotientRUREquiv
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
