import AdS4CFT3.TwistedABJMWeylSymbolicCertificateSpecialization
import AdS4CFT3.TwistedABJMRankThreeLevelOneDenseGenericRegion
/-! # Nonzero symbolic certificate factor is open dense on the physical simplex

If a symbolic coefficient identity has a factor h which
is nonzero at even one positive principal point, the
identity yields exact nonzero-Qdet Weyl-boundary exclusion
on a relatively open dense region of the positive
principal simplex. Along every complexified affine angle
line, evaluation of h is entire: all variables are
chemical exponentials or their exponential inverses.
The identity theorem excludes accumulation of zeroes
unless the line polynomial is identically zero, ruled
out by the nonzero reference.

We do not infer existence of such a SYMBOLIC identity
from existence of one specialized certificate. Both the
identity and one reference nonzero factor are explicit
premises of the physical generic conclusion. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset Set

theorem balanced_chemical_mvpoly_differentiable (p:BalancedChemicalRing)
    (f:ℂ→BalancedChemicalVariable→ℂ)(H:∀i,Differentiable ℂ (fun t=>f t i)):
    Differentiable ℂ (fun t=>MvPolynomial.eval (f t) p):=by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (differentiable_const a)
  | add p q hp hq =>
    have E:(fun t=>MvPolynomial.eval (f t) (p+q))=(fun t=>MvPolynomial.eval (f t) p)+(fun t=>MvPolynomial.eval (f t) q):=by
      funext t;simp only [map_add,Pi.add_apply]
    rw [E];exact hp.add hq
  | mul_X p i hp =>
    have E:(fun t=>MvPolynomial.eval (f t) (p*MvPolynomial.X i))=(fun t=>MvPolynomial.eval (f t) p)*(fun t=>f t i):=by
      funext t;simp only [map_mul,MvPolynomial.eval_X,Pi.mul_apply]
    rw [E];exact hp.mul (H i)

theorem balanced_chemical_mvpoly_continuous(p:BalancedChemicalRing):
    Continuous (fun v:BalancedChemicalVariable→ℂ=>MvPolynomial.eval v p):=by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const (y:=a))
  | add p q hp hq =>
    have E:(fun v:BalancedChemicalVariable→ℂ=>MvPolynomial.eval v (p+q))=
      (fun v=>MvPolynomial.eval v p)+(fun v=>MvPolynomial.eval v q):=by
      funext v;simp only [map_add,Pi.add_apply]
    rw [E];exact hp.add hq
  | mul_X p i hp =>
    have E:(fun v:BalancedChemicalVariable→ℂ=>MvPolynomial.eval v (p*MvPolynomial.X i))=
      (fun v=>MvPolynomial.eval v p)*(fun v=>v i):=by
      funext v;simp only [map_mul,MvPolynomial.eval_X,Pi.mul_apply]
    rw [E];exact hp.mul (continuous_apply i)

def balancedCertificateFactorLine(h:BalancedChemicalRing)(θ ψ:Angles)(t:ℂ):ℂ:=
  balancedChemicalSpecialization (complexChemicalLine θ ψ t) h

theorem balanced_certificate_factor_line_differentiable(h:BalancedChemicalRing)(θ ψ:Angles):
    Differentiable ℂ (balancedCertificateFactorLine h θ ψ):=by
  apply balanced_chemical_mvpoly_differentiable
  intro i
  rcases i with i|i
  · change Differentiable ℂ (fun t=>complexChemicalLine θ ψ t i.castSucc)
    unfold complexChemicalLine;fun_prop
  · change Differentiable ℂ (fun t=>(complexChemicalLine θ ψ t i.castSucc)⁻¹)
    unfold complexChemicalLine
    simp_rw [←Complex.exp_neg]
    fun_prop

theorem balanced_certificate_factor_line_real(h:BalancedChemicalRing)(θ ψ:Angles)(t:ℝ):
    balancedCertificateFactorLine h θ ψ (t:ℂ)=balancedChemicalSpecialization (phaseFugacity (θ+t•(ψ-θ))) h:=by
  unfold balancedCertificateFactorLine
  rw [complex_chemical_line_real]

theorem balanced_certificate_factor_line_eventually_nonzero(h:BalancedChemicalRing)(θ ψ:Angles)
    (R:balancedChemicalSpecialization (phaseFugacity ψ) h≠0):
    ∀ᶠt:ℝ in 𝓝[≠] 0,balancedCertificateFactorLine h θ ψ (t:ℂ)≠0:=by
  let f:=balancedCertificateFactorLine h θ ψ
  have D:Differentiable ℂ f:=balanced_certificate_factor_line_differentiable h θ ψ
  have A:AnalyticOnNhd ℂ f Set.univ:=fun t _=>D.analyticAt t
  have at1:f 1≠0:=by
    unfold f
    rw [show (1:ℂ)=((1:ℝ):ℂ) by norm_num,balanced_certificate_factor_line_real]
    have E:θ+(1:ℝ)•(ψ-θ)=ψ:=by simp <;> abel
    rw [E]
    exact R
  have ev:∀ᶠt:ℂ in 𝓝[≠] 0,f t≠0:=by
    rcases (D.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with H|H
    · have E:=A.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ (0:ℂ)) H
      exact False.elim (at1 (E (Set.mem_univ (1:ℂ))))
    · exact H
  exact (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (fun _ _=>by simp_all)).eventually ev

theorem principal_nearby_balanced_certificate_factor_nonzero(h:BalancedChemicalRing){θ ψ:Angles}
    (P:principalAngles θ)(P':principalAngles ψ)(R:balancedChemicalSpecialization (phaseFugacity ψ) h≠0)
    {ε:ℝ}(ep:0<ε):
    ∃θ':Angles,principalAngles θ'∧‖θ'-θ‖<ε∧balancedChemicalSpecialization (phaseFugacity θ') h≠0:=by
  let F:ℝ→Angles:=fun t=>θ+t•(ψ-θ)
  have C:ContinuousAt F 0:=by unfold F;fun_prop
  have L:Tendsto F (𝓝 0) (𝓝 θ):=by simpa [F] using C.tendsto
  have near:∀ᶠt:ℝ in 𝓝 0,‖F t-θ‖<ε:=
    (L.eventually (Metric.ball_mem_nhds θ ep)).mono (fun _ h=>by simpa [Metric.mem_ball,dist_eq_norm] using h)
  have pos:∀ᶠt:ℝ in 𝓝 0,∀a,0<F t a:=by
    apply eventually_all.mpr
    intro a
    exact (((continuous_apply a).continuousAt.tendsto.comp L).eventually (Ioi_mem_nhds (P.1 a)))
  have total(t:ℝ):∑a:Fin 4,F t a=1:=by
    unfold F
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sum_add_distrib,←mul_sum,sum_sub_distrib,
      P'.2,P.2,sub_self,mul_zero,add_zero]
  have E:=((near.and pos).filter_mono (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))).and
    (balanced_certificate_factor_line_eventually_nonzero h θ ψ R)
  obtain ⟨t,⟨hn,hp⟩,ht⟩:=E.exists
  rw [balanced_certificate_factor_line_real] at ht
  exact ⟨F t,⟨hp,total t⟩,hn,ht⟩

def balancedCertificateSafePrincipal(h:BalancedChemicalRing):Set PrincipalAnglePoint:=
  {θ|balancedChemicalSpecialization (phaseFugacity θ.val) h≠0}

theorem balanced_certificate_safe_principal_dense(h:BalancedChemicalRing)(ψ:PrincipalAnglePoint)
    (R:ψ∈balancedCertificateSafePrincipal h):
    Dense (balancedCertificateSafePrincipal h):=by
  apply Metric.dense_iff.mpr
  intro θ ε ep
  obtain ⟨θ',P,N,H⟩:=principal_nearby_balanced_certificate_factor_nonzero h θ.property ψ.property R ep
  let q:PrincipalAnglePoint:=⟨θ',P⟩
  refine ⟨q,?_,H⟩
  rw [Metric.mem_ball]
  change dist θ' θ.val<ε
  rw [dist_eq_norm]
  exact N

theorem balanced_certificate_safe_principal_open(h:BalancedChemicalRing):
    IsOpen (balancedCertificateSafePrincipal h):=by
  have C:Continuous (fun θ:PrincipalAnglePoint=>balancedChemicalVariableValues (phaseFugacity θ.val)):=by
    apply continuous_pi
    intro i
    rcases i with i|i
    · change Continuous (fun θ:PrincipalAnglePoint=>phaseFugacity θ.val i.castSucc)
      exact (continuous_apply _).comp (phase_fugacity_continuous.comp continuous_subtype_val)
    · change Continuous (fun θ:PrincipalAnglePoint=>(phaseFugacity θ.val i.castSucc)⁻¹)
      exact ((continuous_apply i.castSucc).comp (phase_fugacity_continuous.comp continuous_subtype_val)).inv₀
        (fun θ=>phaseFugacity_nonzero θ.val i.castSucc)
  have E:Continuous (fun θ:PrincipalAnglePoint=>balancedChemicalSpecialization (phaseFugacity θ.val) h):=
    (balanced_chemical_mvpoly_continuous h).comp C
  exact (isOpen_ne:IsOpen {z:ℂ|z≠0}).preimage E

theorem balanced_symbolic_identity_excludes_Weyl_on_open_dense_principal(N k:ℕ)(τ:ℂ)
    (A:WeylBoundaryEquation N→MvPolynomial (WeylBoundaryVariable N) BalancedChemicalRing)
    (h:BalancedChemicalRing)
    (C:∑i:WeylBoundaryEquation N,A i*balancedSymbolicWeylBoundaryEquations N k τ i=MvPolynomial.C h)
    (ψ:PrincipalAnglePoint)(R:ψ∈balancedCertificateSafePrincipal h):
    ∃U:Set PrincipalAnglePoint,IsOpen U∧Dense U∧
      ∀θ∈U,pureWeylBoundaryExcludedAtRank N k τ (phaseFugacity θ.val):=by
  refine ⟨balancedCertificateSafePrincipal h,balanced_certificate_safe_principal_open h,
    balanced_certificate_safe_principal_dense h ψ R,?_⟩
  intro θ H
  exact balanced_symbolic_boundary_certificate_specializes N k τ A h C (phaseFugacity θ.val)
    (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property) H

#print axioms balanced_certificate_safe_principal_dense
#print axioms balanced_symbolic_identity_excludes_Weyl_on_open_dense_principal
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
