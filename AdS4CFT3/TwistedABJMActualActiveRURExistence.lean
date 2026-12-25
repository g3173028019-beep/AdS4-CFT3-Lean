import AdS4CFT3.TwistedABJMActualActiveExactSeparator
import AdS4CFT3.TwistedABJMActualRURResidueCoefficient
import Mathlib.RingTheory.Nullstellensatz

/-! # Finite genuine active RUR existence, with radical certificates

The explicitly integer-separable finite active spectrum
has a monic polynomial of its separator values and
Lagrange-polynomial reconstruction of every saturated
coordinate. The forward eliminated equations vanish
on the actual saturated zero locus, so the complex
Nullstellensatz gives explicit polynomial combinations
for powers of those equations. This is the honest
radical certificate form: no assertion that the saturated
ideal itself has already been proved radical. The
backward substituted equations are actually divisible
by the distinct-root separator polynomial. Thus a
complete algebraic representation exists at every finite
rank, without a phase assumption. This is not an
efficient algorithm or an asymptotic pressure proof.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

theorem actual_active_vanishing_has_power_identity (F:WeylBoundaryPolynomial N)
    (H:∀v:ActualActiveSaturatedPoint N k τ Y,MvPolynomial.eval v.val F=0):
    ∃d:ℕ,∃a:WeylBoundaryVariable N→WeylBoundaryPolynomial N,
      actualActivePolynomialCombination N k τ Y a=F^d:=by
  let I:=Ideal.span (Set.range (actualActiveSaturatedEquations N k τ Y))
  have M:F∈MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I):=by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro v V
    have E:∀u,MvPolynomial.eval v (actualActiveSaturatedEquations N k τ Y u)=0:=by
      intro u
      have U:actualActiveSaturatedEquations N k τ Y u∈I:=Ideal.subset_span ⟨u,rfl⟩
      simpa only [MvPolynomial.aeval_eq_eval] using V _ U
    simpa only [MvPolynomial.aeval_eq_eval] using H ⟨v,E⟩
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at M
  obtain ⟨d,D⟩:=Ideal.mem_radical_iff.mp M
  obtain ⟨a,A⟩:=Ideal.mem_span_range_iff_exists_fun.mp D
  exact ⟨d,a,A⟩

theorem actual_monic_distinct_dvd_of_vanishing {p q:ℂ[X]}(P:p.Monic)(S:p.roots.Nodup)
    (H:∀t,p.IsRoot t→q.IsRoot t):p∣q:=by
  by_cases Z:q=0
  · rw [Z];exact dvd_zero _
  apply (IsAlgClosed.splits p).dvd_of_roots_le_roots P.ne_zero
  apply (Multiset.le_iff_subset S).mpr
  intro t T
  exact (Polynomial.mem_roots Z).mpr (H t ((Polynomial.mem_roots P.ne_zero).mp T))

structure ActualActivePowerRURCertificate(N k:ℕ)(τ:ℂ)(Y:Flavors)
    (p:ℂ[X])(s:WeylBoundaryPolynomial N)(b:WeylBoundaryVariable N→ℂ[X]):Prop where
  elimination : ∃d:ℕ,∃a:WeylBoundaryVariable N→WeylBoundaryPolynomial N,
    actualActivePolynomialCombination N k τ Y a=(p.eval₂ MvPolynomial.C s)^d
  reconstruction : ∀i,∃d:ℕ,∃a:WeylBoundaryVariable N→WeylBoundaryPolynomial N,
    actualActivePolynomialCombination N k τ Y a=(MvPolynomial.X i-(b i).eval₂ MvPolynomial.C s)^d
  rows : ∀i,p∣actualRURSubstitution b (actualActiveSaturatedEquations N k τ Y i)
  separating : p∣actualRURSubstitution b s-X

theorem actual_active_power_rur_exists(ny:∀a,Y a≠0)(B:balanced Y):
    ∃(m:ℕ)(p:ℂ[X])(b:WeylBoundaryVariable N→ℂ[X]),
      p.Monic∧p.roots.Nodup∧ActualActivePowerRURCertificate N k τ Y p
        (actualActiveLinearSeparator (Fintype.equivFin (WeylBoundaryVariable N)) m) b:=by
  let Z:=ActualActiveSaturatedPoint N k τ Y
  letI:Finite (ActiveQuotientPoint N k τ Y):=finite_active_quotient_spectrum N k τ Y
  letI:Finite Z:=Finite.of_injective (actualActiveSaturatedEquiv ny B).symm
    (actualActiveSaturatedEquiv ny B).symm.injective
  letI:Fintype Z:=Fintype.ofFinite Z
  let e:=Fintype.equivFin (WeylBoundaryVariable N)
  obtain ⟨m,M⟩:=actual_finite_active_saturated_separator (N:=N) (k:=k) (τ:=τ) ny B e
  let s:=actualActiveLinearSeparator e m
  let f:Z→ℂ:=fun v=>MvPolynomial.eval v.val s
  have fi:Function.Injective f:=M
  let T:Finset ℂ:=univ.image f
  let p:ℂ[X]:=∏t∈T,(X-C t)
  have pm:p.Monic:=monic_prod_X_sub_C id T
  have pr:p.roots=T.val:=roots_prod_X_sub_C T
  have pn:p.roots.Nodup:=by rw [pr];exact T.nodup
  have expl(t:ℂ):p.IsRoot t↔∃v:Z,f v=t:=by
    rw [←Polynomial.mem_roots pm.ne_zero,pr]
    change t∈T↔_
    simp [T]
  have E(i:WeylBoundaryVariable N):∃q:ℂ[X],∀v:Z,q.eval (f v)=v.val i:=
    (Polynomial.exists_eval_eq_iff f (fun v=>v.val i)).mpr
      (fun v w E=>congrArg (fun x:Z=>x.val i) (fi E))
  choose b Hb using E
  refine ⟨m,p,b,pm,pn,?_⟩
  constructor
  · apply actual_active_vanishing_has_power_identity
    intro v
    rw [actual_rur_elimination_eval]
    exact (expl (f v)).mpr ⟨v,rfl⟩
  · intro i
    apply actual_active_vanishing_has_power_identity
    intro v
    rw [map_sub,MvPolynomial.eval_X,actual_rur_elimination_eval]
    change v.val i-(b i).eval (f v)=0
    rw [Hb i v,sub_self]
  · intro i
    apply actual_monic_distinct_dvd_of_vanishing pm pn
    intro t T
    obtain ⟨v,E⟩:=(expl t).mp T
    change (actualRURSubstitution b (actualActiveSaturatedEquations N k τ Y i)).eval t=0
    rw [actual_rur_substitution_eval,←E]
    have F:(fun u=>(b u).eval (f v))=v.val:=funext (fun u=>Hb u v)
    rw [F]
    exact v.property i
  · apply actual_monic_distinct_dvd_of_vanishing pm pn
    intro t T
    obtain ⟨v,E⟩:=(expl t).mp T
    change (actualRURSubstitution b s-X).eval t=0
    rw [eval_sub,eval_X,actual_rur_substitution_eval,←E]
    have F:(fun u=>(b u).eval (f v))=v.val:=funext (fun u=>Hb u v)
    rw [F]
    exact sub_self _

#print axioms actual_active_power_rur_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
