import AdS4CFT3.TwistedABJMActualActiveRURExistence

/-! # Actual finite signed coefficient existence at arbitrary rank

The radical power certificates are sufficient for exact
active root reconstruction: a complex power vanishing
forces its base to vanish. Distinct-root separator P
then admits a degree < deg P residue polynomial by
Lagrange interpolation of P' A / D, since the genuine
physical denominator never vanishes at an active root.
This closes existence of an exact finite algebraic
coefficient representation for the entire signed
index. It does not claim computational size bounds,
an implemented efficient elimination algorithm, or
generic large-N pressure/coherence asymptotics.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualPowerRUREquiv {p:ℂ[X]}{s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActivePowerRURCertificate N k τ Y p s b):
    ActualActiveSaturatedPoint N k τ Y≃ActualRURRoot p where
  toFun v:=⟨MvPolynomial.eval v.val s,by
    obtain ⟨d,u,U⟩:=A.elimination
    have E:=actual_active_combination_vanishes v u
    rw [U,map_pow,actual_rur_elimination_eval] at E
    exact eq_zero_of_pow_eq_zero E⟩
  invFun t:=⟨fun u=>(b u).eval t.val,fun i=>by
    rw [←actual_rur_substitution_eval]
    exact t.property.dvd (A.rows i)⟩
  left_inv v:=by
    apply Subtype.ext
    funext i
    change (b i).eval (MvPolynomial.eval v.val s)=v.val i
    obtain ⟨d,u,U⟩:=A.reconstruction i
    have E:=actual_active_combination_vanishes v u
    rw [U,map_pow,map_sub,MvPolynomial.eval_X,actual_rur_elimination_eval] at E
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero E)).symm
  right_inv t:=by
    apply Subtype.ext
    change MvPolynomial.eval (fun u=>(b u).eval t.val) s=t.val
    have E:(actualRURSubstitution b s-X).IsRoot t.val:=t.property.dvd A.separating
    change (actualRURSubstitution b s-X).eval t.val=0 at E
    rw [eval_sub,actual_rur_substitution_eval,eval_X] at E
    exact sub_eq_zero.mp E

theorem actual_full_signed_index_power_RUR_exists(ny:∀a,Y a≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ∃(m:ℕ)(p:ℂ[X])(b:WeylBoundaryVariable N→ℂ[X])(r:ℂ[X]),
      p.Monic∧p.roots.Nodup∧ActualActivePowerRURCertificate N k τ Y p
        (actualActiveLinearSeparator (Fintype.equivFin (WeylBoundaryVariable N)) m) b∧
      r.degree<(p.natDegree:WithBot ℕ)∧
      p∣actualRURDenominator N k τ Y H g n b*r-p.derivative*actualRURNumerator N k τ Y H g n b∧
      originalActiveAllGenusIndex g n Bn N k τ ny B H=r.coeff (p.natDegree-1):=by
  obtain ⟨m,p,b,P,S,A⟩:=actual_active_power_rur_exists (N:=N) (k:=k) (τ:=τ) ny B
  let e:ActiveQuotientPoint N k τ Y≃ActualRURRoot p:=
    (actualActiveSaturatedEquiv ny B).trans (actualPowerRUREquiv A)
  let a:=actualRURNumerator N k τ Y H g n b
  let d:=actualRURDenominator N k τ Y H g n b
  let T:=p.roots.toFinset
  have D(t:ℂ)(tR:p.IsRoot t):d.eval t≠0:=by
    unfold d actualRURDenominator
    rw [actual_RUR_poly_substitution_eval]
    change MvPolynomial.eval (e.symm ⟨t,tR⟩).val
      (actualSignedQuotientDenominator N k τ Y H g n)≠0
    exact actual_signed_quotient_polynomial_den_nonzero ny B HL g n (e.symm ⟨t,tR⟩)
  let values(t:ℂ):ℂ:=p.derivative.eval t*a.eval t/d.eval t
  let r:=Lagrange.interpolate T (fun t:ℂ=>t) values
  have Ti:Set.InjOn (fun t:ℂ=>t) T:=fun _ _ _ _ E=>E
  have R:r.degree<(p.natDegree:WithBot ℕ):=by
    have E:=Lagrange.degree_interpolate_lt values Ti
    change r.degree<(p.roots.toFinset.card:WithBot ℕ) at E
    rwa [actual_monic_distinct_root_card S] at E
  have C:p∣d*r-p.derivative*a:=by
    apply actual_monic_distinct_dvd_of_vanishing P S
    intro t tR
    have Tm:t∈T:=Multiset.mem_toFinset.mpr ((Polynomial.mem_roots P.ne_zero).mpr tR)
    have E:r.eval t=values t:=Lagrange.eval_interpolate_at_node values Ti Tm
    change (d*r-p.derivative*a).eval t=0
    rw [eval_sub,eval_mul,eval_mul,E]
    unfold values
    field_simp [D t tR] <;>ring
  refine ⟨m,p,b,r,P,S,A,R,C,?_⟩
  letI:Fintype (ActiveQuotientPoint N k τ Y):=@Fintype.ofFinite _ (finite_active_quotient_spectrum N k τ Y)
  let E:ActiveQuotientPoint N k τ Y≃(↑T:Type):=e.trans (actualRURFinsetEquiv P.ne_zero)
  let f(c:ActiveQuotientPoint N k τ Y):ℂ:=
    MvPolynomial.eval c.val (actualSignedQuotientNumerator N k τ Y H g n)/
    MvPolynomial.eval c.val (actualSignedQuotientDenominator N k τ Y H g n)
  rw [actual_full_signed_index_polynomial_ratio ny B HL g n Bn]
  change (∑c:ActiveQuotientPoint N k τ Y,f c)=r.coeff (p.natDegree-1)
  calc
    _=∑t:(↑T:Type),f (E.symm t):=(Equiv.sum_comp E.symm f).symm
    _=∑t:(↑T:Type),a.eval t.val/d.eval t.val:=by
      apply sum_congr rfl
      intro t _
      unfold a d actualRURNumerator actualRURDenominator
      rw [actual_RUR_poly_substitution_eval,actual_RUR_poly_substitution_eval]
      rfl
    _=∑t∈T,a.eval t/d.eval t:=Finset.sum_coe_sort T (fun t:ℂ=>a.eval t/d.eval t)
    _=_:=actual_rational_root_sum_coefficient P S R C
      (fun t Tm=>D t ((Polynomial.mem_roots P.ne_zero).mp (Multiset.mem_toFinset.mp Tm)))

#print axioms actual_full_signed_index_power_RUR_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
