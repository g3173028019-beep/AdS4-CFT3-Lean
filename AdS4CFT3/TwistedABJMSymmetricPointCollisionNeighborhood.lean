import AdS4CFT3.TwistedABJMSymmetricPointCollisionBezout
import AdS4CFT3.TwistedABJMReducedCollisionRootBound
import AdS4CFT3.TwistedABJMReducedCollisionContinuity
import AdS4CFT3.TwistedABJMPrincipalActiveFiniteSum
/-! # Actual collision-free neighborhood of the equal-angle physical fixture
The exact Gaussian-integer Bezout identities at equal angles
exclude all scalar common-root collision candidates there.
The uniform radius bound confines these candidates to a fixed
compact disk on the principal chemical-angle space. Joint
continuity of both polynomial values therefore excludes all
common-root candidates throughout one principal neighborhood.
This gives actual matter-regular Weyl distinctness on a
physical open neighborhood, although the separate radial
nonresonance condition need not hold at the equal-angle point. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

def symmetricPrincipalAngle:PrincipalAnglePoint:=
  ⟨fun _=>1/4,by constructor
                 · intro a;norm_num
                 · rw [Fin.sum_univ_four];norm_num⟩

theorem phaseFugacity_unit_modulus(θ:Angles)(a:Fin 4):‖phaseFugacity θ a‖=1:=by
  simp [phaseFugacity,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem symmetricPrincipalAngle_fugacity:phaseFugacity symmetricPrincipalAngle.val=symmetricChemical:=by
  funext a
  change Complex.exp ((2*(Real.pi:ℂ)*I)*((1/4:ℝ):ℂ))=I
  rw [show ((2*(Real.pi:ℂ)*I)*((1/4:ℝ):ℂ))=(Real.pi:ℂ)/2*I by push_cast;ring,
    Complex.exp_pi_div_two_mul_I]

theorem compact_common_root_exclusion_near
    (P Q : Flavors × ℂ → ℂ)(PC:Continuous P)(QC:Continuous Q)
    (B:∀θ:PrincipalAnglePoint,∀r,P (phaseFugacity θ.val,r)=0→‖r‖≤81)
    (No:∀r:ℂ,P (symmetricChemical,r)=0→Q (symmetricChemical,r)=0→False):
    ∀ᶠθ in 𝓝 symmetricPrincipalAngle,∀r:ℂ,P (phaseFugacity θ.val,r)=0→Q (phaseFugacity θ.val,r)≠0:=by
  by_contra H
  have seq(n:ℕ):∃θ:PrincipalAnglePoint,∃r:ℂ,
      dist θ symmetricPrincipalAngle<1/((n:ℝ)+1)∧P (phaseFugacity θ.val,r)=0∧Q (phaseFugacity θ.val,r)=0:=by
    by_contra! E
    apply H
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨1/((n:ℝ)+1),by positivity,?_⟩
    intro θ d r p
    exact E θ r d p
  choose θ r close pzero qzero using seq
  have T:Tendsto θ atTop (𝓝 symmetricPrincipalAngle):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun n=>(close n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have HB(n:ℕ):r n∈Metric.closedBall 0 81:=by rw [Metric.mem_closedBall,dist_zero_right];exact B (θ n) (r n) (pzero n)
  obtain ⟨r₀,_,φ,mono,L⟩:=(isCompact_closedBall (0:ℂ) 81).tendsto_subseq HB
  have YT:Tendsto (fun n=>phaseFugacity (θ (φ n)).val) atTop (𝓝 symmetricChemical):=by
    rw [←symmetricPrincipalAngle_fugacity]
    exact (phase_fugacity_continuous.comp continuous_subtype_val).continuousAt.tendsto.comp (T.comp mono.tendsto_atTop)
  have Pair:Tendsto (fun n=>(phaseFugacity (θ (φ n)).val,r (φ n))) atTop (𝓝 (symmetricChemical,r₀)):=
    YT.prodMk_nhds L
  have ZP:P (symmetricChemical,r₀)=0:=tendsto_nhds_unique (PC.continuousAt.tendsto.comp Pair)
    (tendsto_const_nhds.congr (fun n=>(pzero (φ n)).symm))
  have ZQ:Q (symmetricChemical,r₀)=0:=tendsto_nhds_unique (QC.continuousAt.tendsto.comp Pair)
    (tendsto_const_nhds.congr (fun n=>(qzero (φ n)).symm))
  exact No r₀ ZP ZQ

theorem no_common_collision_roots_near_symmetric:
    ∀ᶠθ in 𝓝 symmetricPrincipalAngle,
      (∀r:ℂ,(lowerCollisionRowPolynomial 1 1 (phaseFugacity θ.val) 1).eval r=0→
        (lowerCollisionSlopePolynomial 1 1 (phaseFugacity θ.val) 1).eval r≠0)∧
      (∀r:ℂ,(upperCollisionRowPolynomial 1 1 (phaseFugacity θ.val) 1).eval r=0→
        (upperCollisionSlopePolynomial 1 1 (phaseFugacity θ.val) 1).eval r≠0):=by
  refine (compact_common_root_exclusion_near _ _ lower_ratio_collision_row_continuous lower_ratio_collision_slope_continuous
    ?_ symmetric_lower_no_common_root).and
    (compact_common_root_exclusion_near _ _ upper_ratio_collision_row_continuous upper_ratio_collision_slope_continuous
    ?_ symmetric_upper_no_common_root)
  · intro θ r Z
    exact lower_collision_polynomial_uniform_root_bound (by decide) (phaseFugacity_unit_modulus θ.val) (by simp)
      (by simp) Z
  · intro θ r Z
    exact upper_collision_polynomial_uniform_root_bound (by decide) (phaseFugacity_unit_modulus θ.val) (by simp)
      (by simp) Z

theorem matter_regular_Weyl_distinct_near_symmetric:
    ∀ᶠθ in 𝓝 symmetricPrincipalAngle,∀z:CoeffPoint 2,
      configurationRegular (phaseFugacity θ.val) (lowerTuple z) (upperTuple z)→
      quotientRows 1 1 (phaseFugacity θ.val) (coefficientMap z)=0→
      Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z):=by
  filter_upwards [no_common_collision_roots_near_symmetric] with θ H
  intro z R Q
  constructor
  · by_contra ne
    obtain ⟨ζ,r,E,P,F,D⟩:=lower_physical_collision_common_polynomial_root (by decide)
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property) z R Q
      (noninjective_rank_two_same_root _ ne)
    have Z:ζ=1:=by simpa using E
    rw [Z] at P F
    exact H.1 r P F
  · by_contra ne
    obtain ⟨ζ,r,E,P,F,D⟩:=upper_physical_collision_common_polynomial_root (by decide)
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property) z R Q
      (noninjective_rank_two_same_root _ ne)
    have Z:ζ=1:=by simpa using E
    rw [Z] at P F
    exact H.2 r P F

#print axioms matter_regular_Weyl_distinct_near_symmetric
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
