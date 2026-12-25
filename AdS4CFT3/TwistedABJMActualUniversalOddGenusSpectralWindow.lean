import AdS4CFT3.TwistedABJMActualUniversalOddGenusMoments
import AdS4CFT3.TwistedABJMUniversalGenusSpectralIsolation
/-! # True universal genus spectral noncancellation window, at fixed N

For the original active Weyl spectrum let λ be any actual
nonzero handle. Normalize all genuine eigenvalues by λ and
form the finite projector polynomial onto λ. A window of
consecutive true universal odd-genus signed indices, divided
by the matching λ powers, has an exact linear combination
equal to λ's positive multiplicity. At least one member of
every such window has normalized modulus bounded below by
that multiplicity divided by the projector coefficient norm.

Consequently no asymptotic exponential bound in genus can
have base strictly below the modulus of a genuine handle;
if λ has maximal modulus, the matching upper bound holds.
This closes the fixed-rank genus spectral growth problem
without assuming coherent individual phases. It is not a
fixed-genus large-rank dominance assertion; window degree
and coefficient mass may grow with N. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualUniversalNormalizedHandleSpectrum(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    Quotient (activeWeylSetoid N k τ Y)→ℂ:=
  universalNormalizedSpectrum (actualUniversalHandleEigenvalue ny B H) (actualUniversalHandleEigenvalue ny B H o)

theorem actual_universal_normalized_handle_at_one(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    actualUniversalNormalizedHandleSpectrum ny B H o o=1:=by
  unfold actualUniversalNormalizedHandleSpectrum universalNormalizedSpectrum
  exact div_self (actual_universal_handle_eigenvalue_nonzero ny B L o)

theorem actual_universal_normalized_moment_index(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (o:Quotient (activeWeylSetoid N k τ Y))(p:ℕ):
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    universalFinitePowerMoment (actualUniversalNormalizedHandleSpectrum ny B H o) p=
      actualUniversalOddGenusIndex N k τ ny B H p/(actualUniversalHandleEigenvalue ny B H o)^p:=by
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  unfold actualUniversalNormalizedHandleSpectrum
  rw [universal_normalized_power_moment _ _ (actual_universal_handle_eigenvalue_nonzero ny B L o)]
  rw [actual_universal_odd_genus_index_power_sum ny B]
  rfl

theorem actual_universal_odd_genus_exact_projection(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (o:Quotient (activeWeylSetoid N k τ Y))(p:ℕ):
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    let z:=actualUniversalNormalizedHandleSpectrum ny B H o
    let P:=universalOneSpectralFilter z
    ∑j∈range (P.natDegree+1),P.coeff j*(actualUniversalOddGenusIndex N k τ ny B H (p+j)/
      (actualUniversalHandleEigenvalue ny B H o)^(p+j))=(universalEigenvalueOneMultiplicity z:ℂ):=by
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let z:=actualUniversalNormalizedHandleSpectrum ny B H o
  let P:=universalOneSpectralFilter z
  change (∑j∈range (P.natDegree+1),P.coeff j*(actualUniversalOddGenusIndex N k τ ny B H (p+j)/
      (actualUniversalHandleEigenvalue ny B H o)^(p+j)))=_
  simp_rw [←actual_universal_normalized_moment_index ny B L o]
  exact universal_spectral_filter_exact_window z p

theorem actual_universal_odd_genus_spectral_window_lower(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (o:Quotient (activeWeylSetoid N k τ Y))(p:ℕ):
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    let z:=actualUniversalNormalizedHandleSpectrum ny B H o
    let P:=universalOneSpectralFilter z
    ∃j∈range (P.natDegree+1),
      (universalEigenvalueOneMultiplicity z:ℝ)/(∑d∈range (P.natDegree+1),‖P.coeff d‖)≤
        ‖actualUniversalOddGenusIndex N k τ ny B H (p+j)‖/‖actualUniversalHandleEigenvalue ny B H o‖^(p+j):=by
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let z:=actualUniversalNormalizedHandleSpectrum ny B H o
  let P:=universalOneSpectralFilter z
  have h:z o=1:=actual_universal_normalized_handle_at_one ny B L o
  obtain ⟨j,jp,E⟩:=universal_spectral_filter_window_nonzero z o h p
  change ∃j∈range (P.natDegree+1),_≤_
  refine ⟨j,jp,?_⟩
  change _≤‖universalFinitePowerMoment (actualUniversalNormalizedHandleSpectrum ny B H o) (p+j)‖ at E
  rw [actual_universal_normalized_moment_index ny B L o,norm_div,norm_pow] at E
  exact E

theorem actual_universal_odd_genus_spectral_upper(ny:∀a,Y a≠0)(B:balanced Y)
    (o:Quotient (activeWeylSetoid N k τ Y))
    (M:∀q:Quotient (activeWeylSetoid N k τ Y),‖actualUniversalHandleEigenvalue ny B H q‖≤‖actualUniversalHandleEigenvalue ny B H o‖)(p:ℕ):
    ‖actualUniversalOddGenusIndex N k τ ny B H p‖≤
      (Nat.card (Quotient (activeWeylSetoid N k τ Y)):ℝ)*‖actualUniversalHandleEigenvalue ny B H o‖^p:=by
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  rw [actual_universal_odd_genus_index_power_sum ny B]
  calc
    _≤∑q:Quotient (activeWeylSetoid N k τ Y),‖(actualUniversalHandleEigenvalue ny B H q)^p‖:=norm_sum_le _ _
    _≤∑_:Quotient (activeWeylSetoid N k τ Y),‖actualUniversalHandleEigenvalue ny B H o‖^p:=by
      apply sum_le_sum
      intro q _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (M q) p
    _=_:=by simp [Nat.card_eq_fintype_card,nsmul_eq_mul]

theorem actual_universal_odd_genus_no_lower_exponential(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (o:Quotient (activeWeylSetoid N k τ Y)){a:ℝ}(ap:0≤a)(A:a<‖actualUniversalHandleEigenvalue ny B H o‖)
    (C:ℝ):¬(∀ᶠp:ℕ in atTop,‖actualUniversalOddGenusIndex N k τ ny B H p‖≤C*a^p):=by
  intro E
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let z:=actualUniversalNormalizedHandleSpectrum ny B H o
  let P:=universalOneSpectralFilter z
  let r:=‖actualUniversalHandleEigenvalue ny B H o‖
  let D:=(universalEigenvalueOneMultiplicity z:ℝ)/(∑d∈range (P.natDegree+1),‖P.coeff d‖)
  have rp:0<r:=norm_pos_iff.mpr (actual_universal_handle_eigenvalue_nonzero ny B L o)
  have h:z o=1:=actual_universal_normalized_handle_at_one ny B L o
  have mp:0<universalEigenvalueOneMultiplicity z:=Finset.card_pos.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have Dp:0<D:=div_pos (by exact_mod_cast mp) (universal_spectral_filter_coefficient_mass_positive z)
  have T:Tendsto (fun p:ℕ=>C*(a/r)^p) atTop (𝓝 0):=by
    have T0:=tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ap rp.le) ((div_lt_one rp).mpr A)
    simpa using T0.const_mul C
  obtain ⟨p,E⟩:=eventually_atTop.1 (E.and (T.eventually_lt_const Dp))
  obtain ⟨j,jp,W⟩:=actual_universal_odd_genus_spectral_window_lower ny B L o p
  have Q:=E (p+j) (by omega)
  change D≤‖actualUniversalOddGenusIndex N k τ ny B H (p+j)‖/r^(p+j) at W
  have H:‖actualUniversalOddGenusIndex N k τ ny B H (p+j)‖/r^(p+j)≤C*(a/r)^(p+j):=by
    rw [div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right Q.1 (pow_nonneg rp.le _)
  exact (not_lt_of_ge (W.trans H)) Q.2

#print axioms actual_universal_odd_genus_exact_projection
#print axioms actual_universal_odd_genus_spectral_window_lower
#print axioms actual_universal_odd_genus_no_lower_exponential
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
