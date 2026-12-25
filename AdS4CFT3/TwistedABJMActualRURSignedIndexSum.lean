import AdS4CFT3.TwistedABJMActualActiveRURCertificate
import AdS4CFT3.TwistedABJMActualSignedQuotientPolynomials

/-! # Complete original signed index in a certified univariate coordinate

A successful exact RUR certificate identifies *all* actual
active quotient roots; the original full signed weight is
the literal polynomial ratio obtained by substituting its
monic coefficient reconstruction into the verified
numerator/denominator. Every resulting denominator is
nonzero at every root. All complex signs are retained,
with no assumed phase lower bound or omitted sector.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualRURNumerator(N k:ℕ)(τ:ℂ)(Y H:Flavors)(g:ℕ)(n:Fin 4→ℤ)
    (b:WeylBoundaryVariable N→ℂ[X]):ℂ[X]:=
  MvPolynomial.eval₂ Polynomial.C (fun u=>b (some u)) (actualSignedQuotientNumerator N k τ Y H g n)

def actualRURDenominator(N k:ℕ)(τ:ℂ)(Y H:Flavors)(g:ℕ)(n:Fin 4→ℤ)
    (b:WeylBoundaryVariable N→ℂ[X]):ℂ[X]:=
  MvPolynomial.eval₂ Polynomial.C (fun u=>b (some u)) (actualSignedQuotientDenominator N k τ Y H g n)

theorem actual_RUR_poly_substitution_eval (b:WeylBoundaryVariable N→ℂ[X])(t:ℂ)(P:PhysicalWeightPoly N):
    (MvPolynomial.eval₂ Polynomial.C (fun u=>b (some u)) P).eval t=
      MvPolynomial.eval (fun u=>(b (some u)).eval t) P:=by
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C (fun u=>b (some u)) P)=_
  rw [MvPolynomial.eval₂_comp_left]
  have E:(Polynomial.evalRingHom t).comp (Polynomial.C:ℂ→+*ℂ[X])=RingHom.id ℂ:=by
    ext x;exact Polynomial.eval_C
  rw [E,MvPolynomial.eval₂_id]
  rfl

theorem actual_RUR_denominator_nonzero(ny:∀a,Y a≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    {p:ℂ[X]}{s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b)(g:ℕ)(n:Fin 4→ℤ)(t:ActualRURRoot p):
    (actualRURDenominator N k τ Y H g n b).eval t.val≠0:=by
  unfold actualRURDenominator
  rw [actual_RUR_poly_substitution_eval]
  change MvPolynomial.eval ((actualQuotientRUREquiv ny B A).symm t).val
    (actualSignedQuotientDenominator N k τ Y H g n)≠0
  exact actual_signed_quotient_polynomial_den_nonzero ny B HL g n ((actualQuotientRUREquiv ny B A).symm t)

def actualRURFinsetEquiv {p:ℂ[X]}(hp:p≠0):
    ActualRURRoot p≃(↑p.roots.toFinset : Type) where
  toFun t:=⟨t.val,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr t.property)⟩
  invFun t:=⟨t.val,(Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp t.property)⟩
  left_inv t:=rfl
  right_inv t:=rfl

theorem actual_full_signed_index_RUR_sum(ny:∀a,Y a≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    {p:ℂ[X]}(hp:p≠0){s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    originalActiveAllGenusIndex g n Bn N k τ ny B H=
      ∑t∈p.roots.toFinset,(actualRURNumerator N k τ Y H g n b).eval t/
        (actualRURDenominator N k τ Y H g n b).eval t:=by
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  let e:ActiveQuotientPoint N k τ Y≃(↑p.roots.toFinset : Type):=
    (actualQuotientRUREquiv ny B A).trans (actualRURFinsetEquiv hp)
  let f(c:ActiveQuotientPoint N k τ Y):ℂ:=
    MvPolynomial.eval c.val (actualSignedQuotientNumerator N k τ Y H g n)/
    MvPolynomial.eval c.val (actualSignedQuotientDenominator N k τ Y H g n)
  rw [actual_full_signed_index_polynomial_ratio ny B HL g n Bn]
  change (∑c:ActiveQuotientPoint N k τ Y,f c)=_
  calc
    _=∑t:(↑p.roots.toFinset : Type),f (e.symm t):=(Equiv.sum_comp e.symm f).symm
    _=∑t:(↑p.roots.toFinset : Type),(actualRURNumerator N k τ Y H g n b).eval t.val/
        (actualRURDenominator N k τ Y H g n b).eval t.val:=by
      apply sum_congr rfl
      intro t _
      unfold actualRURNumerator actualRURDenominator
      rw [actual_RUR_poly_substitution_eval,actual_RUR_poly_substitution_eval]
      rfl
    _=_:=Finset.sum_coe_sort p.roots.toFinset (fun t:ℂ=>
      (actualRURNumerator N k τ Y H g n b).eval t/(actualRURDenominator N k τ Y H g n b).eval t)

#print axioms actual_RUR_denominator_nonzero
#print axioms actual_full_signed_index_RUR_sum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
