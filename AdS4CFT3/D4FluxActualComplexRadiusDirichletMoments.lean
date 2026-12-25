import AdS4CFT3.D4FluxActualComplexRadiusMomentRecurrence

/-! # Closed all-order true S⁷ moments of the four complex radii

The actual complex-plane radial Green recurrence and the
true constant sphere integral determine every moment:
    ∫_{S⁷} ∏_a |z_a|^{2e_a}
      = Area(S⁷) × 3! ∏_a e_a!/(|e|+3)!.
This proof is direct on the genuine Cartesian polynomial
Haar functional, independent of the usual probability
Dirichlet ansatz and of the new Gaussian model. It supplies
the exact degree-dependent normalization joining holomorphic
KK angular mode norms to free coordinate oscillator norms.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualComplexRadiusDirichletMoments
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualComplexRadiusMomentRecurrence (radialMoment radial_recurrence radial_moment_zero)
open D4FluxActualHaarCoordinateGram (area)
def multiFact (e:Ex):ℕ:=∏a:Fin 4,(e a).factorial
theorem multiFact_step (e:Ex) (a:Fin 4):
    multiFact (e+Finsupp.single a 1)=(e a+1)*multiFact e:=by
  classical
  unfold multiFact
  have H(b:Fin 4):((e+Finsupp.single a 1:Ex) b).factorial=
      (if b=a then e a+1 else 1)*(e b).factorial:=by
    by_cases E:b=a
    · subst b;simp [Finsupp.add_apply,Nat.factorial_succ]
    · simp [Finsupp.add_apply,Finsupp.single_apply,E,Ne.symm E]
  simp_rw [H,Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq'];simp
theorem true_complex_radius_moment (e:Ex):
    radialMoment e=area*6*(multiFact e:ℂ)/((e.degree+3).factorial:ℂ):=by
  generalize D:e.degree=n
  induction n using Nat.strong_induction_on generalizing e with
  | ind n IH=>
    by_cases H:e=0
    · subst e
      have E:n=0:=by simpa using D.symm
      subst n
      norm_num [radial_moment_zero,multiFact]
    · have E:∃a:Fin 4,e a≠0:=by
        by_contra! Z
        apply H
        ext i
        exact Z i
      obtain ⟨a,ha⟩:=E
      let p:=e-Finsupp.single a 1
      have F:p+Finsupp.single a 1=e:=Finsupp.sub_add_single_one_cancel ha
      have A:=congrArg Finsupp.degree F
      rw [map_add,Finsupp.degree_single,D] at A
      have B:p.degree<n:=by omega
      rw [←F,radial_recurrence,IH p.degree B p rfl,multiFact_step,←A,show p.degree+1+3=p.degree+4 by omega]
      have Rf:(p.degree+4).factorial=(p.degree+4)*(p.degree+3).factorial:=by
        change (p.degree+3+1).factorial=(p.degree+3+1)*(p.degree+3).factorial
        exact Nat.factorial_succ _
      rw [Rf]
      have Q:((p.degree:ℂ)+4)≠0:=by exact_mod_cast (show p.degree+4≠0 by omega)
      have R:(((p.degree+3).factorial:ℕ):ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (p.degree+3)
      push_cast
      field_simp [Q,R] <;>ring
end AdS4CFT3.D4FluxActualComplexRadiusDirichletMoments
#print axioms AdS4CFT3.D4FluxActualComplexRadiusDirichletMoments.true_complex_radius_moment
