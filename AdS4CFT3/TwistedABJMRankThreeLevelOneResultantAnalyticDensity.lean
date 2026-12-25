import AdS4CFT3.TwistedABJMRankThreeLevelOneSymbolicResultant
import AdS4CFT3.TwistedABJMRankThreeLevelOneRationalJointSample
import AdS4CFT3.TwistedABJMRankThreeSquareRationalPrincipalAngles
import AdS4CFT3.TwistedABJMRankThreeSquareTwoOrientationCertificate
import AdS4CFT3.TwistedABJMRankThreeLevelOneSampleOpenExclusion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
/-! # Chemical resultant generically avoids zero on the principal simplex
The fixed-degree actual square resultant is a polynomial in four
chemical fugacities. Along a complexification of any real affine
angle segment toward the exact rational reference, its evaluation
is entire holomorphic. The reference point has both inequivalent
resultants nonzero, so their product is not identically zero.
The isolated-zero theorem guarantees nonvanishing at arbitrarily
small nonzero real perturbations of any principal point along
that line. This gives a route to an open dense no-common-root
chemical region rather than just a neighborhood of the sample.
The actual finite chiral classification still requires genuine
generic integer-independent angles and pure-Weyl exclusion
remains a separate condition for full index continuity. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset Set

def complexChemicalLine(θ ψ:Angles)(t:ℂ):Flavors:=
  fun a=>Complex.exp ((2*(Real.pi:ℂ)*I)*((θ a:ℂ)+t*((ψ a:ℂ)-(θ a:ℂ))))

theorem complex_chemical_line_real(θ ψ:Angles)(t:ℝ):
    complexChemicalLine θ ψ (t:ℂ)=phaseFugacity (θ+t•(ψ-θ)):=by
  funext a
  unfold complexChemicalLine phaseFugacity
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  push_cast <;> rfl

theorem mvpoly_evaluation_line_differentiable (p:MvPolynomial (Fin 4) ℂ)
    (f:ℂ→Flavors)(H:∀a,Differentiable ℂ (fun t=>f t a)):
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

def chemicalResultantLine(θ ψ:Angles)(t:ℂ):ℂ:=
  MvPolynomial.eval (complexChemicalLine θ ψ t) levelOneChemicalResultant*
    MvPolynomial.eval (orientDoublets (complexChemicalLine θ ψ t) true false) levelOneChemicalResultant

theorem chemical_resultant_line_differentiable(θ ψ:Angles):
    Differentiable ℂ (chemicalResultantLine θ ψ):=by
  have H(a:Fin 4):Differentiable ℂ (fun t=>complexChemicalLine θ ψ t a):=by
    unfold complexChemicalLine;fun_prop
  have H'(a:Fin 4):Differentiable ℂ (fun t=>orientDoublets (complexChemicalLine θ ψ t) true false a):=by
    fin_cases a
    · exact H 1
    · exact H 0
    · exact H 2
    · exact H 3
  exact (mvpoly_evaluation_line_differentiable levelOneChemicalResultant _ H).mul
    (mvpoly_evaluation_line_differentiable levelOneChemicalResultant _ H')

theorem rational_chemical_resultant_nonzero:levelOneSquareResultant rationalSquareY≠0:=
  level_one_resultant_nonzero_of_no_common_roots rational_square_balanced
    rational_square_quartic_leading_nonzero rational_joint_no_common_roots

theorem rational_swap_chemical_resultant_nonzero:levelOneSquareResultant rationalSquareSwapY≠0:=
  level_one_resultant_nonzero_of_no_common_roots rational_square_swap_balanced
    rational_square_swap_quartic_leading_nonzero rational_swap_joint_no_common_roots

theorem chemical_resultant_line_nonzero_at_reference(θ:Angles):
    chemicalResultantLine θ rationalSquareAngles 1≠0:=by
  have E:complexChemicalLine θ rationalSquareAngles 1=rationalSquareY:=by
    rw [show (1:ℂ)=((1:ℝ):ℂ) by norm_num,complex_chemical_line_real]
    have H:θ+(1:ℝ)•(rationalSquareAngles-θ)=rationalSquareAngles:=by simp <;> abel
    rw [H,rational_square_phase_realization]
  unfold chemicalResultantLine
  rw [E,level_one_chemical_resultant_eval rational_square_balanced]
  change levelOneSquareResultant rationalSquareY*
    MvPolynomial.eval rationalSquareSwapY levelOneChemicalResultant≠0
  rw [level_one_chemical_resultant_eval rational_square_swap_balanced]
  exact mul_ne_zero rational_chemical_resultant_nonzero rational_swap_chemical_resultant_nonzero

theorem chemical_resultant_line_eventually_nonzero(θ:Angles):
    ∀ᶠt:ℂ in 𝓝[≠] 0,chemicalResultantLine θ rationalSquareAngles t≠0:=by
  let f:=chemicalResultantLine θ rationalSquareAngles
  have D:Differentiable ℂ f:=chemical_resultant_line_differentiable _ _
  have A:AnalyticOnNhd ℂ f Set.univ:=fun t _=>D.analyticAt t
  rcases (D.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with H|H
  · have E:=A.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ (0:ℂ)) H
    exact False.elim (chemical_resultant_line_nonzero_at_reference θ (E (Set.mem_univ (1:ℂ))))
  · exact H

theorem chemical_resultant_line_real_eventually_nonzero(θ:Angles):
    ∀ᶠt:ℝ in 𝓝[≠] 0,chemicalResultantLine θ rationalSquareAngles (t:ℂ)≠0:=
  (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    (fun _ _=>by simp_all)).eventually (chemical_resultant_line_eventually_nonzero θ)

theorem principal_level_one_leading_nonzero {θ:Angles}(P:principalAngles θ):
    levelOneQuarticLeading (phaseFugacity θ)≠0:=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (phaseFugacity_nonzero θ 0)) (phaseFugacity_nonzero θ 2))
    (sub_ne_zero.mpr (Ne.symm (phase_pair_not_inverse P (a:=0) (b:=1) (by decide))))

theorem principal_level_one_resultant_nonzero_of_line {θ:Angles}(P:principalAngles θ){t:ℝ}
    (P':principalAngles (θ+t•(rationalSquareAngles-θ)))
    (H:chemicalResultantLine θ rationalSquareAngles (t:ℂ)≠0):
    levelOneSquareResultant (phaseFugacity (θ+t•(rationalSquareAngles-θ)))≠0∧
      levelOneSquareResultant (orientDoublets (phaseFugacity (θ+t•(rationalSquareAngles-θ))) true false)≠0:=by
  unfold chemicalResultantLine at H
  rw [complex_chemical_line_real,level_one_chemical_resultant_eval (phaseFugacity_balanced P'),
    level_one_chemical_resultant_eval (orientDoublets_balanced (phaseFugacity_balanced P') true false)] at H
  exact ⟨left_ne_zero_of_mul H,right_ne_zero_of_mul H⟩

theorem principal_level_one_nearby_two_nonzero_resultants {θ:Angles}(P:principalAngles θ)
    {ε:ℝ}(ep:0<ε):
    ∃θ':Angles,principalAngles θ'∧‖θ'-θ‖<ε∧
      levelOneSquareResultant (phaseFugacity θ')≠0∧
      levelOneSquareResultant (orientDoublets (phaseFugacity θ') true false)≠0:=by
  let ψ:=rationalSquareAngles
  let F:ℝ→Angles:=fun t=>θ+t•(ψ-θ)
  have C:ContinuousAt F 0:=by unfold F;fun_prop
  have L:Tendsto F (𝓝 0) (𝓝 θ):=by simpa [F] using C.tendsto
  have near:∀ᶠt:ℝ in 𝓝 0,‖F t-θ‖<ε:=
    (L.eventually (Metric.ball_mem_nhds θ ep)).mono (fun _ h=>by simpa [Metric.mem_ball,dist_eq_norm] using h)
  have pos:∀ᶠt:ℝ in 𝓝 0,∀a,0<F t a:=by
    apply eventually_all.mpr
    intro a
    exact (((continuous_apply a).continuousAt.tendsto.comp L).eventually (Ioi_mem_nhds (P.1 a)))
  have sum(t:ℝ):∑a:Fin 4,F t a=1:=by
    unfold F ψ
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sum_add_distrib,←mul_sum,sum_sub_distrib,
      rational_square_angles_principal.2,P.2,sub_self,mul_zero,add_zero]
  have A:=((near.and pos).filter_mono (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))).and
    (chemical_resultant_line_real_eventually_nonzero θ)
  obtain ⟨t,⟨hn,hp⟩,H⟩:=A.exists
  have P':principalAngles (F t):=⟨hp,sum t⟩
  exact ⟨F t,P',hn,principal_level_one_resultant_nonzero_of_line P P' H⟩

#print axioms principal_level_one_nearby_two_nonzero_resultants
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
