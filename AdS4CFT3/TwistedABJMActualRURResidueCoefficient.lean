import AdS4CFT3.TwistedABJMActualRURSignedIndexSum
import Mathlib.LinearAlgebra.Lagrange

/-! # Exact algebraic residue coefficient for the whole physical signed sum

Let P be a monic univariate active-spectrum polynomial with
distinct roots, A,D the literal substituted signed weight
polynomials, and R a polynomial of degree < deg P.
The finite algebraic identity
    P ∣ D*R - P'*A
certifies the exact original signed root sum as the single
coefficient R[deg P-1]. Every D(root) is already nonzero
by the genuine active saturation certificate. Lagrange's
coefficient identity proves this without approximating any
individual root or assuming sign coherence. This is an
exact finite-rank certificate method; it does not assert
that a compact certificate is available at every rank,
nor that the resulting coefficient has a prescribed
large-N asymptotic.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_monic_distinct_root_product {p:ℂ[X]}(P:p.Monic)(D:p.roots.Nodup):
    p=∏t∈p.roots.toFinset,(X-C t):=by
  have E:= (IsAlgClosed.splits p).eq_prod_roots_of_monic P
  have F:p.roots.toFinset.val=p.roots:=by rw [Multiset.toFinset_val,D.dedup]
  rw [←F] at E
  exact E

theorem actual_monic_distinct_root_card {p:ℂ[X]}(D:p.roots.Nodup):
    p.roots.toFinset.card=p.natDegree:=by
  rw [Multiset.toFinset_card_of_nodup D,←(IsAlgClosed.splits p).natDegree_eq_card_roots]

theorem actual_monic_root_derivative {p:ℂ[X]}(P:p.Monic)(D:p.roots.Nodup)
    {t:ℂ}(T:t∈p.roots.toFinset):
    p.derivative.eval t=∏j∈p.roots.toFinset.erase t,(t-j):=by
  let s:=p.roots.toFinset
  have E:p=∏j∈s,(X-C j):=actual_monic_distinct_root_product P D
  have F:(∏j∈s,(X-C j))=(∏j∈s.erase t,(X-C j))*(X-C t):=
    (Finset.prod_erase_mul _ _ T).symm
  change p.derivative.eval t=∏j∈s.erase t,(t-j)
  conv_lhs=>rw [E,F,derivative_mul]
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero,
    derivative_sub,derivative_X,derivative_C,sub_zero,eval_one,mul_one,zero_add,eval_prod]

theorem actual_monic_root_derivative_nonzero {p:ℂ[X]}(P:p.Monic)(D:p.roots.Nodup)
    {t:ℂ}(T:t∈p.roots.toFinset):
    p.derivative.eval t≠0:=by
  rw [actual_monic_root_derivative P D T]
  exact prod_ne_zero_iff.mpr fun j J=>sub_ne_zero.mpr (fun E=>(Finset.mem_erase.mp J).1 E.symm)

theorem actual_rational_root_sum_coefficient {p a d r:ℂ[X]}
    (P:p.Monic)(S:p.roots.Nodup)(R:r.degree<(p.natDegree:WithBot ℕ))
    (C:p∣d*r-p.derivative*a)
    (D:∀t∈p.roots.toFinset,d.eval t≠0):
    (∑t∈p.roots.toFinset,a.eval t/d.eval t)=r.coeff (p.natDegree-1):=by
  let s:=p.roots.toFinset
  have N:s.card=p.natDegree:=actual_monic_distinct_root_card S
  have deg:r.degree<(s.card:WithBot ℕ):=by rwa [N]
  have Inj:Set.InjOn (fun t:ℂ=>t) s:=fun _ _ _ _ E=>E
  have L:=Lagrange.coeff_eq_sum (s:=s) (v:=fun t:ℂ=>t) Inj deg
  rw [N] at L
  rw [L]
  apply sum_congr rfl
  intro t T
  have rtp:p.IsRoot t:=(Polynomial.mem_roots P.ne_zero).mp (Multiset.mem_toFinset.mp T)
  have E:(d*r-p.derivative*a).IsRoot t:=rtp.dvd C
  change (d*r-p.derivative*a).eval t=0 at E
  rw [eval_sub,eval_mul,eval_mul] at E
  have F:d.eval t*r.eval t=p.derivative.eval t*a.eval t:=sub_eq_zero.mp E
  have J:=actual_monic_root_derivative P S T
  change a.eval t/d.eval t=r.eval t/(∏j∈s.erase t,(t-j))
  rw [←J]
  exact (div_eq_div_iff (D t T) (actual_monic_root_derivative_nonzero P S T)).mpr (by
    rw [mul_comm (a.eval t),mul_comm (r.eval t)]
    exact F.symm)

theorem actual_full_signed_index_RUR_coefficient(ny:∀a,Y a≠0)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    {p:ℂ[X]}(P:p.Monic)(S:p.roots.Nodup){s:WeylBoundaryPolynomial N}{b:WeylBoundaryVariable N→ℂ[X]}
    (A:ActualActiveRURCertificate N k τ Y p s b)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (r:ℂ[X])(R:r.degree<(p.natDegree:WithBot ℕ))
    (C:p∣actualRURDenominator N k τ Y H g n b*r-p.derivative*actualRURNumerator N k τ Y H g n b):
    originalActiveAllGenusIndex g n Bn N k τ ny B H=r.coeff (p.natDegree-1):=by
  rw [actual_full_signed_index_RUR_sum ny B HL P.ne_zero A g n Bn]
  apply actual_rational_root_sum_coefficient P S R C
  intro t T
  exact actual_RUR_denominator_nonzero ny B HL A g n
    ⟨t,(Polynomial.mem_roots P.ne_zero).mp (Multiset.mem_toFinset.mp T)⟩

#print axioms actual_rational_root_sum_coefficient
#print axioms actual_full_signed_index_RUR_coefficient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
