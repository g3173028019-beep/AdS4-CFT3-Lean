import AdS4CFT3.TwistedABJMActualUniversalRootHandleBridge
import AdS4CFT3.TwistedABJMActualUniversalOddGenusMoments
/-! # Quantitative actual reflected competing modulus and phase loss

For two central principal flavor points paired by the exact
physical half-turn involution at even positive k, τ=1,
universal g=3 and n=-1, let the larger and smaller standard
selected coefficients be C+ and C−. Supplying genuine actual
selected orbital sequences with those limits forces an
actual reflected competing orbital at the smaller point
whose modulus exceeds its native selected orbit by at least
exp(δ N^{3/2}) eventually, for every 0<δ<C+−C−.

If the actual signed full pressure at the smaller point
instead follows C−, while the actual larger orbital tends
to C+, its full coherence |Z|/A must be at most
exp(−δ N^{3/2}) eventually; this does not assume existence
of an absolute-pressure limit or identify what forces the
phase deficit. The true full sum nonzero condition is made
explicit when invoking logarithmic pressure. Thus a genuine
leading phase-loss alternative is separated from a selected
branch identification, without declaring generic dominance
or an unconditional full large-rank limit. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def principalUniversalActualCoherence(N k:ℕ)(θ:Angles)(P:principalAngles θ):ℝ:=
  ‖principalUniversalActualIndex N k θ P‖/principalUniversalActualAbsolute N k θ P

theorem principal_universal_orbital_le_absolute {N k:ℕ}{θ:Angles}(P:principalAngles θ)
    (o:Quotient (activeWeylSetoid N k 1 (phaseFugacity θ))):
    ‖actualUniversalHandleEigenvalue (phaseFugacity_nonzero θ) (phaseFugacity_balanced P)
      (principalHalfFugacity θ) o‖≤principalUniversalActualAbsolute N k θ P:=by
  unfold actualUniversalHandleEigenvalue principalUniversalActualAbsolute actualAllGenusAbsoluteSum
  letI:Fintype (Quotient (activeWeylSetoid N k 1 (phaseFugacity θ))):=
    @Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k 1 (phaseFugacity_nonzero θ) (phaseFugacity_balanced P))
  exact single_le_sum (fun _ _=>norm_nonneg _) (mem_univ o)

theorem principal_universal_actual_coherence_eq_phase_deficit {θ:Angles}(P:principalAngles θ)
    {N k:ℕ}(hk:0<k)(Apos:0<principalUniversalActualAbsolute N k θ P):
    principalUniversalActualCoherence N k θ P=
      actualAllGenusCoherenceRatio 3 universalThreePhysicalFlux universal_three_physical_flux_balanced N k 1
        (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ):=by
  have E:=actual_signed_norm_is_absolute_times_coherence (N:=N) hk (τ:=1) (by simp)
    (fun a=>by simp [phaseFugacity,Complex.norm_exp,Complex.mul_re,Complex.mul_im]) (phaseFugacity_balanced P) (principal_half_fugacity_valid P)
    3 universalThreePhysicalFlux universal_three_physical_flux_balanced Apos
  change ‖principalUniversalActualIndex N k θ P‖=principalUniversalActualAbsolute N k θ P* _ at E
  unfold principalUniversalActualCoherence
  rw [E]
  exact mul_div_cancel_left₀ _ Apos.ne'

theorem principal_universal_orbital_scaled_log_le_absolute {N k:ℕ}{θ:Angles}(P:principalAngles θ)
    (o:Quotient (activeWeylSetoid N k 1 (phaseFugacity θ))):
    principalUniversalOrbitalScaledLog P o≤principalUniversalAbsoluteScaledLog k θ P N:=by
  have np:0<‖actualUniversalHandleEigenvalue (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ) o‖:=
    norm_pos_iff.mpr (actual_universal_handle_eigenvalue_nonzero _ _ (principal_half_fugacity_valid P) o)
  exact div_le_div_of_nonneg_right (Real.log_le_log np (principal_universal_orbital_le_absolute P o)) (by unfold physicalExtensiveScale;positivity)

theorem actual_reflected_absolute_eventual_lower {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ)
    {k:ℕ}(hk:0<k)(Ek:Even k)
    (o:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ)))
    (S:Tendsto (fun N=>principalUniversalOrbitalScaledLog P (o N)) atTop
      (𝓝 (selectedGenusThreePhysicalCoefficient k θ)))
    {v:ℝ}(V:v<selectedGenusThreePhysicalCoefficient k θ):
    ∀ᶠN:ℕ in atTop,v<principalUniversalAbsoluteScaledLog k (principalHalfTurnReflection θ)
      (principal_half_turn_reflection_angles P (fun a=>(A a).2)).1 N:=by
  rw [principal_universal_absolute_scaled_log_reflected P A hk Ek]
  filter_upwards [S.eventually_const_lt V] with N E
  exact E.trans_le (principal_universal_orbital_scaled_log_le_absolute P (o N))

theorem actual_reflected_competing_exponential_ratio
    {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ){k:ℕ}(hk:0<k)(Ek:Even k)
    (o:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ)))
    (S:Tendsto (fun N=>principalUniversalOrbitalScaledLog P (o N)) atTop
      (𝓝 (selectedGenusThreePhysicalCoefficient k θ)))
    (p:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity (principalHalfTurnReflection θ))))
    (L:Tendsto (fun N=>principalUniversalOrbitalScaledLog (principal_half_turn_reflection_angles P (fun a=>(A a).2)).1 (p N))
      atTop (𝓝 (selectedGenusThreePhysicalCoefficient k (principalHalfTurnReflection θ))))
    {δ:ℝ}(D:δ<selectedGenusThreePhysicalCoefficient k θ-selectedGenusThreePhysicalCoefficient k (principalHalfTurnReflection θ)):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
    let w:=fun {N:ℕ}=>actualUniversalHandleEigenvalue (N:=N) (k:=k) (τ:=1)
      (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ')
    ∃q:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ')),
      ∀ᶠN:ℕ in atTop,Real.exp (δ*physicalExtensiveScale N)<‖w (q N)‖/‖w (p N)‖:=by
  dsimp only
  let θ':=principalHalfTurnReflection θ
  let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
  obtain ⟨q,Q⟩:=reflected_selected_competitor_sequence P A hk Ek o S
  refine ⟨q,?_⟩
  have T: Tendsto (fun N=>principalUniversalOrbitalScaledLog P' (q N)-principalUniversalOrbitalScaledLog P' (p N))
      atTop (𝓝 (selectedGenusThreePhysicalCoefficient k θ-selectedGenusThreePhysicalCoefficient k θ')):=Q.sub L
  filter_upwards [T.eventually_const_lt D,eventually_ge_atTop (1:ℕ)] with N E hn
  let w:=actualUniversalHandleEigenvalue (N:=N) (k:=k) (τ:=1)
    (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ')
  have qpos:0<‖w (q N)‖:=norm_pos_iff.mpr (actual_universal_handle_eigenvalue_nonzero _ _ (principal_half_fugacity_valid P') _)
  have ppos:0<‖w (p N)‖:=norm_pos_iff.mpr (actual_universal_handle_eigenvalue_nonzero _ _ (principal_half_fugacity_valid P') _)
  have scale:0<physicalExtensiveScale N:=by unfold physicalExtensiveScale;positivity
  change δ<Real.log ‖w (q N)‖/physicalExtensiveScale N-Real.log ‖w (p N)‖/physicalExtensiveScale N at E
  rw [←sub_div] at E
  have E':δ*physicalExtensiveScale N<Real.log (‖w (q N)‖/‖w (p N)‖):=by
    rw [Real.log_div qpos.ne' ppos.ne']
    exact (lt_div_iff₀ scale).mp E
  have J:=Real.exp_lt_exp.mpr E'
  rw [Real.exp_log (div_pos qpos ppos)] at J
  exact J

theorem actual_reflected_signed_small_pressure_forces_exponential_coherence_loss
    {θ:Angles}(P:principalAngles θ)(A:centralPrincipalAngles θ){k:ℕ}(hk:0<k)(Ek:Even k)
    (o:∀N:ℕ,Quotient (activeWeylSetoid N k 1 (phaseFugacity θ)))
    (S:Tendsto (fun N=>principalUniversalOrbitalScaledLog P (o N)) atTop
      (𝓝 (selectedGenusThreePhysicalCoefficient k θ)))
    (F:Tendsto (principalUniversalFullScaledLog k (principalHalfTurnReflection θ)
      (principal_half_turn_reflection_angles P (fun a=>(A a).2)).1) atTop
      (𝓝 (selectedGenusThreePhysicalCoefficient k (principalHalfTurnReflection θ))))
    (nz:∀ᶠN:ℕ in atTop,principalUniversalActualIndex N k (principalHalfTurnReflection θ)
      (principal_half_turn_reflection_angles P (fun a=>(A a).2)).1≠0)
    {δ:ℝ}(D:δ<selectedGenusThreePhysicalCoefficient k θ-selectedGenusThreePhysicalCoefficient k (principalHalfTurnReflection θ)):
    ∀ᶠN:ℕ in atTop,principalUniversalActualCoherence N k (principalHalfTurnReflection θ)
      (principal_half_turn_reflection_angles P (fun a=>(A a).2)).1≤Real.exp (-δ*physicalExtensiveScale N):=by
  let θ':=principalHalfTurnReflection θ
  let P':=(principal_half_turn_reflection_angles P (fun a=>(A a).2)).1
  obtain ⟨q,Q⟩:=reflected_selected_competitor_sequence P A hk Ek o S
  have T:Tendsto (fun N=>principalUniversalFullScaledLog k θ' P' N-principalUniversalOrbitalScaledLog P' (q N))
      atTop (𝓝 (selectedGenusThreePhysicalCoefficient k θ'-selectedGenusThreePhysicalCoefficient k θ)):=F.sub Q
  have E:selectedGenusThreePhysicalCoefficient k θ'-selectedGenusThreePhysicalCoefficient k θ< -δ:=by linarith
  filter_upwards [T.eventually_lt_const E,nz,eventually_ge_atTop (1:ℕ)] with N L NZ hn
  let w:=actualUniversalHandleEigenvalue (N:=N) (k:=k) (τ:=1)
    (phaseFugacity_nonzero θ') (phaseFugacity_balanced P') (principalHalfFugacity θ') (q N)
  have wp:0<‖w‖:=norm_pos_iff.mpr (actual_universal_handle_eigenvalue_nonzero _ _ (principal_half_fugacity_valid P') _)
  have zp:0<‖principalUniversalActualIndex N k θ' P'‖:=norm_pos_iff.mpr NZ
  have V:‖w‖≤principalUniversalActualAbsolute N k θ' P':=principal_universal_orbital_le_absolute P' (q N)
  have scale:0<physicalExtensiveScale N:=by unfold physicalExtensiveScale;positivity
  change Real.log ‖principalUniversalActualIndex N k θ' P'‖/physicalExtensiveScale N-Real.log ‖w‖/physicalExtensiveScale N< -δ at L
  rw [←sub_div] at L
  have E':Real.log (‖principalUniversalActualIndex N k θ' P'‖/‖w‖)< -δ*physicalExtensiveScale N:=by
    rw [Real.log_div zp.ne' wp.ne']
    exact (div_lt_iff₀ scale).mp L
  have J:=Real.exp_lt_exp.mpr E'
  rw [Real.exp_log (div_pos zp wp)] at J
  unfold principalUniversalActualCoherence
  exact (div_le_div_of_nonneg_left zp.le wp V).trans J.le

#print axioms actual_reflected_absolute_eventual_lower
#print axioms actual_reflected_competing_exponential_ratio
#print axioms actual_reflected_signed_small_pressure_forces_exponential_coherence_loss
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
