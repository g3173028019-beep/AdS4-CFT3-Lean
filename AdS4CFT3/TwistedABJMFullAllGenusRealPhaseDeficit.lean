import AdS4CFT3.TwistedABJMFullAllGenusUnitTauReality
/-! # Exact full signed-complex phase deficit at any physical genus

Separating the full sum of moduli from the actual
complete signed sum gives the nonnegative per-orbit
phase deficit |w|−Re w. Compensated antiunitary reality
ensures that the imaginary parts cancel exactly even
when the individual weights are complex. This gives
the exact real pressure/loss identity for every
balanced magnetic vector, every genus and unit τ.

It isolates, rather than assumes away, the cancellation
problem which obstructs a large-rank inference from a
maximal-modulus or selected-saddle estimate. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualAllGenusAbsoluteSum(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):ℝ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  ∑o:Quotient (activeWeylSetoid N k τ Y),‖physicalWeylOrbitalWeight g n Bn ny B H o‖

def actualAllGenusPhaseDeficit(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):ℝ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  ∑o:Quotient (activeWeylSetoid N k τ Y),
    (‖physicalWeylOrbitalWeight g n Bn ny B H o‖-(physicalWeylOrbitalWeight g n Bn ny B H o).re)

theorem actual_all_genus_phase_deficit_nonnegative(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    0≤actualAllGenusPhaseDeficit g n Bn N k τ ny B H:=by
  unfold actualAllGenusPhaseDeficit
  apply sum_nonneg
  intro o _
  exact sub_nonneg.mpr (Complex.re_le_norm _)

theorem actual_all_genus_phase_deficit_identity_re(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):
    (originalActiveAllGenusIndex g n Bn N k τ ny B H).re=
      actualAllGenusAbsoluteSum g n Bn N k τ ny B H-actualAllGenusPhaseDeficit g n Bn N k τ ny B H:=by
  unfold originalActiveAllGenusIndex actualAllGenusAbsoluteSum actualAllGenusPhaseDeficit
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  rw [Complex.re_sum,Finset.sum_sub_distrib]
  ring

theorem actual_all_genus_signed_phase_deficit_identity
    (hk:0<k)(T:‖τ‖=1)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H=
      ((actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H-
        actualAllGenusPhaseDeficit g n Bn N k τ (unit_chemical_ne_zero U) B H:ℝ):ℂ):=by
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    exact actual_all_genus_phase_deficit_identity_re g n Bn N k τ (unit_chemical_ne_zero U) B H
  · simp only [Complex.ofReal_im]
    exact complete_original_all_genus_index_real hk T U B HL g n Bn

#print axioms actual_all_genus_phase_deficit_nonnegative
#print axioms actual_all_genus_signed_phase_deficit_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
