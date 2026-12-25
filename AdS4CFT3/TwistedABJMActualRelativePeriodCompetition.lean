import AdS4CFT3.TwistedABJMActualRelativePeriodSelectedGap
import AdS4CFT3.TwistedABJMActualReflectionSelectedPressureObstruction
/-! # All k≥5 periodic source constraint on large-N whole-spectrum competition

Under a true relative periodic chemical shift 1/k at fixed τ=1,
the full original universal genus-three index is identical for every N,
as is its absolute weight budget. The generic principal sample
previously established has a strict difference between the archival
selected-branch coefficients. Hence not both actual complete
scaled log index limits can equal these respective coefficients.

More directly, if the larger archival coefficient is realized by a
genuine original active orbital sequence, its images on the other
side are actual competing vacua with the SAME signed weights at
every N. Provided the second (smaller) selected orbital coefficient
is also realized by an actual sequence, these competitors eventually
have larger modulus. Existence and convergence of those selected
sequences remain explicit hypotheses. This identifies a constraint
on whole-index dominance, not a disproof of single-branch formulas. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

theorem relative_period_holonomy_unit {k:ℕ}(hk:0<k)(m:ℤ)(τ:ℂ):
    relativeTopologicalHolonomy k (relativeUnitPhase ((m:ℝ)/(k:ℝ))) τ=τ:=by
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  unfold relativeTopologicalHolonomy
  rw [relative_unit_phase_nat_pow,show (k:ℝ)*((m:ℝ)/(k:ℝ))=(m:ℝ) by field_simp [K],
    relative_unit_phase_int,div_one]

theorem relative_period_principal_angles {θ:Angles}(P:principalAngles θ){s:ℝ}
    (A:centralPrincipalAngles (relativeTiltAngles θ s)):
    principalAngles (relativeTiltAngles θ s):=by
  refine ⟨fun a=>(A a).1,?_⟩
  unfold relativeTiltAngles
  simp only [Pi.add_apply,sum_add_distrib,P.2,relative_real_tilt_sum,add_zero]

theorem relative_period_original_orbit_competitor {N k:ℕ}(hk:0<k){θ:Angles}(P:principalAngles θ)
    (m:ℤ)(P':principalAngles (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))))(τ:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ (phaseFugacity θ))):
    ∃q:Quotient (activeWeylSetoid N k τ (phaseFugacity (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))))),
      physicalWeylOrbitalWeight g n Bn (phaseFugacity_nonzero (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))))
        (phaseFugacity_balanced P') (principalHalfFugacity (relativeTiltAngles θ ((m:ℝ)/(k:ℝ)))) q=
      physicalWeylOrbitalWeight g n Bn (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ) o:=by
  let s:ℝ:=(m:ℝ)/(k:ℝ)
  let c:=relativeUnitPhase s
  let t:=relativeUnitHalfPhase s
  let Y:=phaseFugacity θ
  let Y':=phaseFugacity (relativeTiltAngles θ s)
  let H:=principalHalfFugacity θ
  let H':=principalHalfFugacity (relativeTiltAngles θ s)
  let ny:=phaseFugacity_nonzero θ
  let B:=phaseFugacity_balanced P
  let W:=physicalWeylOrbitalWeight g n Bn ny B H o
  let F:(τ':ℂ)→{A:Flavors // (∀a,A a≠0)∧balanced A}→Prop:=
    fun τ' A=>∃q:Quotient (activeWeylSetoid N k τ' A.val),
      physicalWeylOrbitalWeight g n Bn A.property.1 A.property.2 H' q=W
  have nc:c≠0:=relative_unit_phase_nonzero s
  have T:t^2=c:=relative_unit_half_phase_square s
  have E:F (relativeTopologicalHolonomy k c τ)
      ⟨relativeTopologicalFlavor c Y,relative_topological_flavor_nonzero nc ny,relative_topological_flavor_balanced nc B⟩:=by
    refine ⟨relativeTopologicalOrbitEquiv nc ny o,?_⟩
    have E:=relative_topological_orbit_weight (H:=H) nc ny B (relative_unit_half_phase_nonzero s) T g n Bn o
    rw [←relative_tilt_principal_half_fugacity θ s] at E
    exact E
  have Dτ:relativeTopologicalHolonomy k c τ=τ:=relative_period_holonomy_unit hk m τ
  rw [Dτ] at E
  have DY:(⟨Y',phaseFugacity_nonzero _,phaseFugacity_balanced P'⟩:{A:Flavors // (∀a,A a≠0)∧balanced A})=
      ⟨relativeTopologicalFlavor c Y,relative_topological_flavor_nonzero nc ny,
        relative_topological_flavor_balanced nc B⟩:=
    Subtype.ext (relative_tilt_phase_fugacity θ s)
  exact Eq.mp (congrArg (F τ) DY).symm E

theorem relative_period_universal_full_index {k:ℕ}(hk:0<k){θ:Angles}(P:principalAngles θ)
    (m:ℤ)(P':principalAngles (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))))(N:ℕ):
    principalUniversalActualIndex N k (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))) P'=
      principalUniversalActualIndex N k θ P:=by
  let Θ:PrincipalAnglePoint:=⟨θ,P⟩
  let s:ℝ:=(m:ℝ)/(k:ℝ)
  have B: -min (θ 0) (θ 1)<s∧s<min (θ 2) (θ 3):=(relative_tilt_principal_iff P.2 s).mp P'
  have E:=relative_topological_principal_period hk Θ m B 3 universalThreePhysicalFlux
    universal_three_physical_flux_balanced N 1
  rw [principal_active_index_is_original _ _ universal_three_physical_flux_balanced,
    principal_active_index_is_original _ _ universal_three_physical_flux_balanced] at E
  exact E

theorem relative_period_universal_absolute_index {k:ℕ}(hk:0<k){θ:Angles}(P:principalAngles θ)
    (m:ℤ)(P':principalAngles (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))))(N:ℕ):
    principalUniversalActualAbsolute N k (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))) P'=
      principalUniversalActualAbsolute N k θ P:=by
  let s:ℝ:=(m:ℝ)/(k:ℝ)
  let c:=relativeUnitPhase s
  let t:=relativeUnitHalfPhase s
  let Y:=phaseFugacity θ
  let Y':=phaseFugacity (relativeTiltAngles θ s)
  let H:=principalHalfFugacity θ
  let H':=principalHalfFugacity (relativeTiltAngles θ s)
  let ny:=phaseFugacity_nonzero θ
  let B:=phaseFugacity_balanced P
  let F:(τ':ℂ)→{A:Flavors // (∀a,A a≠0)∧balanced A}→ℝ:=
    fun τ' A=>actualAllGenusAbsoluteSum 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
      N k τ' A.property.1 A.property.2 H'
  have nc:c≠0:=relative_unit_phase_nonzero s
  have T:t^2=c:=relative_unit_half_phase_square s
  have E:=relative_topological_absolute_budget (N:=N) (k:=k) (τ:=1) (H:=H)
    nc ny B (relative_unit_half_phase_nonzero s) T 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
  have Dτ:relativeTopologicalHolonomy k c (1:ℂ)=1:=relative_period_holonomy_unit hk m 1
  rw [Dτ,←relative_tilt_principal_half_fugacity θ s] at E
  have DY:(⟨Y',phaseFugacity_nonzero _,phaseFugacity_balanced P'⟩:{A:Flavors // (∀a,A a≠0)∧balanced A})=
      ⟨relativeTopologicalFlavor c Y,relative_topological_flavor_nonzero nc ny,
        relative_topological_flavor_balanced nc B⟩:=
    Subtype.ext (relative_tilt_phase_fugacity θ s)
  exact (congrArg (F 1) DY).trans E

theorem relative_period_universal_full_pressure_equal {k:ℕ}(hk:0<k){θ:Angles}(P:principalAngles θ)
    (m:ℤ)(P':principalAngles (relativeTiltAngles θ ((m:ℝ)/(k:ℝ)))):
    principalUniversalFullScaledLog k (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))) P'=
      principalUniversalFullScaledLog k θ P:=by
  funext N
  unfold principalUniversalFullScaledLog
  rw [relative_period_universal_full_index hk P m P']

theorem relative_period_selected_coefficient_gap {k:ℕ}(hk:0<k){θ:Angles}{s:ℝ}
    (P:centralPrincipalAngles θ)(P':centralPrincipalAngles (relativeTiltAngles θ s))
    (G:selectedGenusThreeShapeSquared (relativeTiltAngles θ s)<selectedGenusThreeShapeSquared θ):
    selectedGenusThreePhysicalCoefficient k (relativeTiltAngles θ s)<selectedGenusThreePhysicalCoefficient k θ:=by
  have E:=selected_genus_three_coefficient_square k P
  have F:=selected_genus_three_coefficient_square k P'
  have pos:0<8*Real.pi^2*(k:ℝ)/9:=by positivity
  have S:(selectedGenusThreePhysicalCoefficient k (relativeTiltAngles θ s))^2<
    (selectedGenusThreePhysicalCoefficient k θ)^2:=by rw [E,F];exact mul_lt_mul_of_pos_left G pos
  nlinarith [selected_genus_three_coefficient_nonnegative k P,selected_genus_three_coefficient_nonnegative k P']

theorem relative_period_selected_full_pressure_not_both {k:ℕ}(hk:0<k){θ:Angles}
    (P:principalAngles θ)(A:centralPrincipalAngles θ)(m:ℤ)
    (P':principalAngles (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))))
    (A':centralPrincipalAngles (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))))
    (G:selectedGenusThreeShapeSquared (relativeTiltAngles θ ((m:ℝ)/(k:ℝ)))<selectedGenusThreeShapeSquared θ):
    ¬(Tendsto (principalUniversalFullScaledLog k θ P) atTop (𝓝 (selectedGenusThreePhysicalCoefficient k θ))∧
      Tendsto (principalUniversalFullScaledLog k (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))) P') atTop
        (𝓝 (selectedGenusThreePhysicalCoefficient k (relativeTiltAngles θ ((m:ℝ)/(k:ℝ)))))):=by
  rintro ⟨L,R⟩
  rw [relative_period_universal_full_pressure_equal hk P m P'] at R
  exact (relative_period_selected_coefficient_gap hk A A' G).ne (tendsto_nhds_unique R L)

theorem relative_period_generic_full_pressure_constraint {k:ℕ}(hk:5≤k):
    ∃(θ:Angles)(P:principalAngles θ)(P':principalAngles (relativeTiltAngles θ (1/(k:ℝ)))),
      centralPrincipalAngles θ∧centralPrincipalAngles (relativeTiltAngles θ (1/(k:ℝ)))∧
      integerIndependent θ∧integerIndependent (relativeTiltAngles θ (1/(k:ℝ)))∧
      selectedGenusThreePhysicalCoefficient k (relativeTiltAngles θ (1/(k:ℝ)))<selectedGenusThreePhysicalCoefficient k θ∧
      ¬(Tendsto (principalUniversalFullScaledLog k θ P) atTop (𝓝 (selectedGenusThreePhysicalCoefficient k θ))∧
        Tendsto (principalUniversalFullScaledLog k (relativeTiltAngles θ (1/(k:ℝ))) P') atTop
          (𝓝 (selectedGenusThreePhysicalCoefficient k (relativeTiltAngles θ (1/(k:ℝ)))))):=by
  have K:0<k:=by omega
  have K':0<(k:ℝ):=by exact_mod_cast K
  have U:1/(k:ℝ)≤1/5:=one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  obtain ⟨θ,P,A,A',I,G⟩:=relative_period_generic_shape_gap (one_div_pos.mpr K') U
  let P':=relative_period_principal_angles P A'
  refine ⟨θ,P,P',A,A',I,?_,relative_period_selected_coefficient_gap K A A' G,?_⟩
  · simpa only [Int.cast_one] using relative_period_integer_independent I K 1
  · exact relative_period_selected_full_pressure_not_both K P A 1 P' A' G

theorem relative_period_actual_competitor_sequence {k:ℕ}(hk:0<k){θ:Angles}(P:principalAngles θ)
    (m:ℤ)(P':principalAngles (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))))
    (o:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ)))
    (S:Tendsto (fun N=>principalUniversalOrbitalScaledLog P (o N)) atTop
      (𝓝 (selectedGenusThreePhysicalCoefficient k θ))):
    ∃q:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity (relativeTiltAngles θ ((m:ℝ)/(k:ℝ))))),
      Tendsto (fun N=>principalUniversalOrbitalScaledLog P' (q N)) atTop
        (𝓝 (selectedGenusThreePhysicalCoefficient k θ)):=by
  choose q Q using fun N=>relative_period_original_orbit_competitor hk P m P' 1
    3 universalThreePhysicalFlux universal_three_physical_flux_balanced (o N)
  refine ⟨q,S.congr ?_⟩
  intro N
  unfold principalUniversalOrbitalScaledLog
  rw [Q N]

#print axioms relative_period_original_orbit_competitor
#print axioms relative_period_generic_full_pressure_constraint
#print axioms relative_period_actual_competitor_sequence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
