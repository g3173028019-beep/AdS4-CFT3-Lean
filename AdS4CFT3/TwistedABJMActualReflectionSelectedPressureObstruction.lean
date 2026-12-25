import AdS4CFT3.TwistedABJMPrincipalSelectedCoefficientReflectionGap
import AdS4CFT3.TwistedABJMActualFlavorReflectionPressure
/-! # Exact conditional obstruction to two reflected selected-saddle identifications

For positive even fixed k, τ=1, g=3, n_a=−1, both principal
flavor points that were paired by the general reflection
have the SAME actual complete finite signed index modulus,
for every N. This follows from the true finite spectrum and
weight covariance, not a large-rank approximation. The
standard selected-handle coefficient is strictly different
on a pair of genuine generic principal points (proved by
the prior open-neighborhood rational comparison). The
complete scaled log index therefore cannot tend to the
standard selected coefficient at both of these points.

This is a restriction on identifying the whole sum with a
chosen branch throughout the physical chamber, not a
contradiction to the archival selected-branch theorem.
In particular it does not establish which point fails, or
whether cancellation, competing larger roots or absence of
a full-index limit is responsible. An additional conditional
absolute-budget statement below isolates a genuine
competing-modulus lower bound if an actual selected orbit
family with the larger selected coefficient is supplied. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def universalThreePhysicalFlux:Fin 4→ℤ:=fun _=>-1

theorem universal_three_physical_flux_balanced:∑a:Fin 4,universalThreePhysicalFlux a=2*(1-(3:ℤ)):=by
  norm_num [universalThreePhysicalFlux,Fin.sum_univ_four]

theorem universal_three_physical_flux_reflected:halfTurnFluxReflection universalThreePhysicalFlux=universalThreePhysicalFlux:=by
  funext a;fin_cases a <;>rfl

def principalUniversalActualIndex(N k:ℕ)(θ:Angles)(P:principalAngles θ):ℂ:=
  originalActiveAllGenusIndex 3 universalThreePhysicalFlux universal_three_physical_flux_balanced N k 1
    (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ)

def principalUniversalActualAbsolute(N k:ℕ)(θ:Angles)(P:principalAngles θ):ℝ:=
  actualAllGenusAbsoluteSum 3 universalThreePhysicalFlux universal_three_physical_flux_balanced N k 1
    (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ)

def principalUniversalFullScaledLog(k:ℕ)(θ:Angles)(P:principalAngles θ)(N:ℕ):ℝ:=
  Real.log ‖principalUniversalActualIndex N k θ P‖/physicalExtensiveScale N

def principalUniversalAbsoluteScaledLog(k:ℕ)(θ:Angles)(P:principalAngles θ)(N:ℕ):ℝ:=
  Real.log (principalUniversalActualAbsolute N k θ P)/physicalExtensiveScale N

theorem universal_three_general_phase_one(N:ℕ):halfTurnGeneralFluxPhase N universalThreePhysicalFlux=1:=by
  have E:universalThreePhysicalFlux 0+universalThreePhysicalFlux 1=(-2:ℤ):=by norm_num [universalThreePhysicalFlux]
  unfold halfTurnGeneralFluxPhase
  rw [E,show (-2:ℤ)= -(2:ℤ) by norm_num,zpow_neg]
  have F:((-1:ℂ)^(N*N))^(2:ℤ)=1:=by
    rw [show ((-1:ℂ)^(N*N))^(2:ℤ)=((-1:ℂ)^(N*N))^2 by norm_num,
      ←pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow]
  rw [F,inv_one]

theorem principal_universal_actual_index_reflected {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ)
    {k:ℕ}(hk:0<k)(Ek:Even k)(N:ℕ):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
    principalUniversalActualIndex N k θ' P'=principalUniversalActualIndex N k θ P:=by
  dsimp only
  let θ':=principalHalfTurnReflection θ
  let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
  have E:=principal_reflection_general_full_index (N:=N) P (fun a=>(A a).2)
    (τ:=1) one_ne_zero hk 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
  dsimp only at E
  have T:halfTurnHolonomy k 1=1:=by unfold halfTurnHolonomy;rw [Ek.neg_pow,one_pow,mul_one]
  rw [T,universal_three_general_phase_one,one_mul] at E
  let F : {n:Fin 4→ℤ // ∑a:Fin 4,n a=2*(1-(3:ℤ))}→ℂ:=
    fun s=>originalActiveAllGenusIndex 3 s.val s.property N k 1
      (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ')
  have B:(⟨universalThreePhysicalFlux,universal_three_physical_flux_balanced⟩:{n:Fin 4→ℤ // ∑a:Fin 4,n a=2*(1-(3:ℤ))})=
      ⟨halfTurnFluxReflection universalThreePhysicalFlux,half_turn_flux_reflection_balanced universal_three_physical_flux_balanced⟩:=
    Subtype.ext universal_three_physical_flux_reflected.symm
  exact (congrArg F B).trans E

theorem principal_universal_actual_absolute_reflected {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ)
    {k:ℕ}(hk:0<k)(Ek:Even k)(N:ℕ):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
    principalUniversalActualAbsolute N k θ' P'=principalUniversalActualAbsolute N k θ P:=by
  dsimp only
  let θ':=principalHalfTurnReflection θ
  let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
  let ny:=phaseFugacity_nonzero θ
  let B:=phaseFugacity_balanced P
  have E:=joint_half_turn_absolute_budget (N:=N) ny B (principal_half_fugacity_valid P)
    (τ:=1) one_ne_zero hk 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
  have T:halfTurnHolonomy k 1=1:=by unfold halfTurnHolonomy;rw [Ek.neg_pow,one_pow,mul_one]
  rw [T,←principal_half_turn_reflection_half_lift θ] at E
  let F : {Y:Flavors // (∀a,Y a≠0)∧balanced Y}→{n:Fin 4→ℤ // ∑a:Fin 4,n a=2*(1-(3:ℤ))}→ℝ:=
    fun s t=>actualAllGenusAbsoluteSum 3 t.val t.property N k 1 s.property.1 s.property.2 (principalHalfFugacity θ')
  have DY:(⟨phaseFugacity θ',⟨phaseFugacity_nonzero θ',phaseFugacity_balanced P'⟩⟩:{Y:Flavors // (∀a,Y a≠0)∧balanced Y})=
      ⟨halfTurnFlavorReflection (phaseFugacity θ),⟨half_turn_flavor_reflection_nonzero ny,half_turn_flavor_reflection_balanced B⟩⟩:=
    Subtype.ext (principal_half_turn_reflection_phase θ)
  have Dn:(⟨universalThreePhysicalFlux,universal_three_physical_flux_balanced⟩:{n:Fin 4→ℤ // ∑a:Fin 4,n a=2*(1-(3:ℤ))})=
      ⟨halfTurnFluxReflection universalThreePhysicalFlux,half_turn_flux_reflection_balanced universal_three_physical_flux_balanced⟩:=
    Subtype.ext universal_three_physical_flux_reflected.symm
  exact (congrArg₂ F DY Dn).trans E

theorem principal_universal_full_scaled_log_reflected {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ)
    {k:ℕ}(hk:0<k)(Ek:Even k):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
    principalUniversalFullScaledLog k θ' P'=principalUniversalFullScaledLog k θ P:=by
  dsimp only
  funext N
  unfold principalUniversalFullScaledLog
  rw [principal_universal_actual_index_reflected P A hk Ek N]

theorem principal_universal_absolute_scaled_log_reflected {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ)
    {k:ℕ}(hk:0<k)(Ek:Even k):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
    principalUniversalAbsoluteScaledLog k θ' P'=principalUniversalAbsoluteScaledLog k θ P:=by
  dsimp only
  funext N
  unfold principalUniversalAbsoluteScaledLog
  rw [principal_universal_actual_absolute_reflected P A hk Ek N]

theorem actual_reflection_selected_full_pressure_not_both {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ)
    {k:ℕ}(hk:0<k)(Ek:Even k)
    (G:selectedGenusThreeShapeSquared (principalHalfTurnReflection θ)<selectedGenusThreeShapeSquared θ):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
    ¬(Tendsto (principalUniversalFullScaledLog k θ P) atTop (𝓝 (selectedGenusThreePhysicalCoefficient k θ))∧
      Tendsto (principalUniversalFullScaledLog k θ' P') atTop (𝓝 (selectedGenusThreePhysicalCoefficient k θ'))):=by
  dsimp only
  intro ⟨L,R⟩
  rw [principal_universal_full_scaled_log_reflected P A hk Ek] at R
  exact (selected_genus_three_reflection_gap_of_shape hk A G).ne (tendsto_nhds_unique R L)

theorem generic_actual_reflection_selected_full_pressure_not_both {k:ℕ}(hk:0<k)(Ek:Even k):
    ∃(θ:Angles)(P:principalAngles θ)(A:centralPrincipalAngles θ),
      integerIndependent θ∧integerIndependent (principalHalfTurnReflection θ)∧
      let θ':=principalHalfTurnReflection θ
      let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
      selectedGenusThreePhysicalCoefficient k θ'<selectedGenusThreePhysicalCoefficient k θ∧
      ¬(Tendsto (principalUniversalFullScaledLog k θ P) atTop (𝓝 (selectedGenusThreePhysicalCoefficient k θ))∧
        Tendsto (principalUniversalFullScaledLog k θ' P') atTop (𝓝 (selectedGenusThreePhysicalCoefficient k θ'))):=by
  obtain ⟨θ,P,A,I,G⟩:=generic_selected_reflection_shape_gap
  exact ⟨θ,P,A,I,principal_half_turn_reflection_integer_independent P I,
    selected_genus_three_reflection_gap_of_shape hk A G,actual_reflection_selected_full_pressure_not_both P A hk Ek G⟩

/-- Conditional competitor obstruction: a supplied actual selected orbital
family on the larger-coefficient side forces the reflected absolute
pressure, if it converges at all, to be at least that coefficient. -/
theorem actual_reflection_absolute_growth_ge_selected {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ)
    {k:ℕ}(hk:0<k)(Ek:Even k)
    (o:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ)))
    (S:Tendsto (fun N=>Real.log ‖physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
        (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ) (o N)‖/physicalExtensiveScale N)
      atTop (𝓝 (selectedGenusThreePhysicalCoefficient k θ)))
    {v:ℝ}(L:Tendsto (principalUniversalAbsoluteScaledLog k (principalHalfTurnReflection θ)
        (principal_half_turn_reflection_angles P (fun a=>(A a).2)).1) atTop (𝓝 v)):
    selectedGenusThreePhysicalCoefficient k θ≤v:=by
  rw [principal_universal_absolute_scaled_log_reflected P A hk Ek] at L
  apply le_of_tendsto_of_tendsto S L
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N H
  let ny:=phaseFugacity_nonzero θ
  let B:=phaseFugacity_balanced P
  let Hf:=principalHalfFugacity θ
  have nz:0<‖physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced ny B Hf (o N)‖:=
    norm_pos_iff.mpr (original_active_all_genus_orbital_weight_nonzero ny B (principal_half_fugacity_valid P)
      3 universalThreePhysicalFlux universal_three_physical_flux_balanced (o N))
  letI:Fintype (Quotient (activeWeylSetoid N k 1 (phaseFugacity θ))):=
    @Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k 1 ny B)
  have V:‖physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced ny B Hf (o N)‖≤
      principalUniversalActualAbsolute N k θ P:=by
    unfold principalUniversalActualAbsolute actualAllGenusAbsoluteSum
    exact single_le_sum (fun _ _=>norm_nonneg _) (mem_univ (o N))
  have sc:0≤physicalExtensiveScale N:=by unfold physicalExtensiveScale;positivity
  exact div_le_div_of_nonneg_right (Real.log_le_log nz V) sc

/-- An actual orbit is transported, not merely its contribution
to the absolute budget. For the universal genus-three data its
complex signed weight is identical after reflection. -/
theorem principal_universal_reflected_competitor_exists {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ)
    {N k:ℕ}(hk:0<k)(Ek:Even k)
    (o:Quotient (activeWeylSetoid N k 1 (phaseFugacity θ))):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
    ∃q:Quotient (activeWeylSetoid N k 1 (phaseFugacity θ')),
      physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
        (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ') q=
      physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
        (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ) o:=by
  dsimp only
  let θ':=principalHalfTurnReflection θ
  let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
  let ny:=phaseFugacity_nonzero θ
  let B:=phaseFugacity_balanced P
  obtain ⟨c,nc,C⟩:=half_turn_paired_compensation_exists (τ:=1) hk one_ne_zero
  let W:=physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
    ny B (principalHalfFugacity θ) o
  let F : (t:ℂ)→{Y:Flavors // (∀a,Y a≠0)∧balanced Y}→
     {n:Fin 4→ℤ // ∑a:Fin 4,n a=2*(1-(3:ℤ))}→Prop :=
    fun t s m=>∃q:Quotient (activeWeylSetoid N k t s.val),
      physicalWeylOrbitalWeight 3 m.val m.property s.property.1 s.property.2 (principalHalfFugacity θ') q=W
  have E:F (halfTurnHolonomy k 1)
      ⟨halfTurnFlavorReflection (phaseFugacity θ),⟨half_turn_flavor_reflection_nonzero ny,half_turn_flavor_reflection_balanced B⟩⟩
      ⟨halfTurnFluxReflection universalThreePhysicalFlux,half_turn_flux_reflection_balanced universal_three_physical_flux_balanced⟩:=by
    refine ⟨jointHalfTurnOrbitEquiv ny nc one_ne_zero C o,?_⟩
    have H:=joint_half_turn_orbit_weight ny B (principal_half_fugacity_valid P) nc one_ne_zero C
      3 universalThreePhysicalFlux universal_three_physical_flux_balanced o
    rw [←principal_half_turn_reflection_half_lift θ,universal_three_general_phase_one,one_mul] at H
    exact H
  have T:halfTurnHolonomy k 1=1:=by unfold halfTurnHolonomy;rw [Ek.neg_pow,one_pow,mul_one]
  rw [T] at E
  have DY:(⟨phaseFugacity θ',⟨phaseFugacity_nonzero θ',phaseFugacity_balanced P'⟩⟩:{Y:Flavors // (∀a,Y a≠0)∧balanced Y})=
      ⟨halfTurnFlavorReflection (phaseFugacity θ),⟨half_turn_flavor_reflection_nonzero ny,half_turn_flavor_reflection_balanced B⟩⟩:=
    Subtype.ext (principal_half_turn_reflection_phase θ)
  have Dn:(⟨universalThreePhysicalFlux,universal_three_physical_flux_balanced⟩:{n:Fin 4→ℤ // ∑a:Fin 4,n a=2*(1-(3:ℤ))})=
      ⟨halfTurnFluxReflection universalThreePhysicalFlux,half_turn_flux_reflection_balanced universal_three_physical_flux_balanced⟩:=
    Subtype.ext universal_three_physical_flux_reflected.symm
  exact (Eq.mp (congrArg₂ (F 1) DY Dn).symm E)

def principalUniversalOrbitalScaledLog {N k:ℕ}{θ:Angles}(P:principalAngles θ)
    (o:Quotient (activeWeylSetoid N k 1 (phaseFugacity θ))):ℝ:=
  Real.log ‖physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
    (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ) o‖/physicalExtensiveScale N

theorem reflected_selected_competitor_sequence {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ)
    {k:ℕ}(hk:0<k)(Ek:Even k)
    (o:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ)))
    (S:Tendsto (fun N=>principalUniversalOrbitalScaledLog P (o N)) atTop
      (𝓝 (selectedGenusThreePhysicalCoefficient k θ))):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
    ∃q:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ')),
      Tendsto (fun N=>principalUniversalOrbitalScaledLog P' (q N)) atTop
        (𝓝 (selectedGenusThreePhysicalCoefficient k θ)):=by
  dsimp only
  choose q hq using fun N=>principal_universal_reflected_competitor_exists P A hk Ek (o N)
  refine ⟨q,S.congr ?_⟩
  intro N
  unfold principalUniversalOrbitalScaledLog
  rw [hq N]

/-- If both selected-orbit limits in the archival theorem are
realized in the actual common principal convention, and the
strict shape gap holds, the reflected larger selected orbit
has strictly larger modulus than the native selected orbit at
the smaller-coefficient point, for all sufficiently large N. -/
theorem actual_reflected_competitor_eventually_strictly_larger
    {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ){k:ℕ}(hk:0<k)(Ek:Even k)
    (G:selectedGenusThreeShapeSquared (principalHalfTurnReflection θ)<selectedGenusThreeShapeSquared θ)
    (o:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ)))
    (S:Tendsto (fun N=>principalUniversalOrbitalScaledLog P (o N)) atTop
      (𝓝 (selectedGenusThreePhysicalCoefficient k θ)))
    (p:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity (principalHalfTurnReflection θ))))
    (L:Tendsto (fun N=>principalUniversalOrbitalScaledLog (principal_half_turn_reflection_angles P (fun a=>(A a).2)).1 (p N))
      atTop (𝓝 (selectedGenusThreePhysicalCoefficient k (principalHalfTurnReflection θ)))):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
    ∃q:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ')),
      (∀ᶠN:ℕ in atTop,‖physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
        (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ') (p N)‖<
      ‖physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
        (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ') (q N)‖):=by
  dsimp only
  obtain ⟨q,T⟩:=reflected_selected_competitor_sequence P A hk Ek o S
  have gap:=selected_genus_three_reflection_gap_of_shape hk A G
  refine ⟨q,?_⟩
  filter_upwards [L.eventually_lt T gap,eventually_ge_atTop (1:ℕ)] with N E H
  let θ':=principalHalfTurnReflection θ
  let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
  let w:Quotient (activeWeylSetoid N k 1 (phaseFugacity θ'))→ℂ:=
    physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
    (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ')
  have np:0<‖w (p N)‖:=norm_pos_iff.mpr (original_active_all_genus_orbital_weight_nonzero
    (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principal_half_fugacity_valid P')
    3 universalThreePhysicalFlux universal_three_physical_flux_balanced (p N))
  have nq:0<‖w (q N)‖:=norm_pos_iff.mpr (original_active_all_genus_orbital_weight_nonzero
    (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principal_half_fugacity_valid P')
    3 universalThreePhysicalFlux universal_three_physical_flux_balanced (q N))
  have scale:0<physicalExtensiveScale N:=by unfold physicalExtensiveScale;positivity
  change Real.log ‖w (p N)‖/physicalExtensiveScale N<Real.log ‖w (q N)‖/physicalExtensiveScale N at E
  exact (Real.strictMonoOn_log.lt_iff_lt np nq).mp ((div_lt_div_iff_of_pos_right scale).mp E)

#print axioms generic_actual_reflection_selected_full_pressure_not_both
#print axioms actual_reflection_absolute_growth_ge_selected
#print axioms actual_reflected_competitor_eventually_strictly_larger
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
