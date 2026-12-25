import AdS4CFT3.HydroNonlinearRNCompression
import AdS4CFT3.HydroNonlinearRNSpectralTomography

/-!
# An if-and-only-if spectral test for two asymptotic shock reservoirs

The input spectra are the two homogeneous reservoirs in their own rest
frames, not a translationally invariant spectrum of the discontinuity.
At one fixed nonzero *physical* wave number (arbitrary on either
side), two UV-subtracted absorption moments identify whether a
future-directed, entropy-producing ideal front can join them at the
specified compression. The thermal measurements need not have equal
temperatures and their distinct continua must be subtracted separately.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open Real Set
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

/-- In particular this isolates the composition equation of the actual
unsquared solution; it is not an extra hypothesis about a bulk state. -/
theorem composition_of_jump {Q r z P R : ℝ} (rp : 0<r) (p : 1<z) (J : JumpSolution Q r z P R) :
    RN.numberDensity P R^2=densityRatioSq z*RN.numberDensity Q r^2 ∧
    horizonComposition P=horizonComposition Q*compositionLoss z := by
  have zp:=zero_lt_one.trans p
  have a:=physical_front_flux (RN.pressure Q r) (RN.numberDensity Q r) (rapidity (leftStrain z))
  have b:=physical_front_flux (RN.pressure P R) (RN.numberDensity P R) (rapidity (rightStrain z))
  have l:=rapidity_realizes (show 0<leftStrain z by unfold leftStrain; positivity)
  have d:=rapidity_realizes (show 0<rightStrain z by unfold rightStrain; positivity)
  rw [l.2] at a; rw [d.2] at b
  have e:=congrArg (fun t:ℝ=>t^2) J.carrier_flux
  change currentLab _ _^2=currentLab _ _^2 at e
  rw [a.2.2,b.2.2] at e
  refine ⟨(conserved_carriers zp).mp e,?_⟩
  rw [←eos_composition J.positive_radius P,←eos_composition rp Q,J.pressure_ratio]
  exact composition_jump zp (by unfold RN.pressure; positivity) e

theorem jump_state_unique {Q r z P R X S : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (p : 1<z)
    (J : JumpSolution Q r z P R) (J' : JumpSolution Q r z X S) : P=X ∧ R=S := by
  have h:=composition_of_jump rp p J
  have h':=composition_of_jump rp p J'
  have eq:=composition_strict.injOn (hot_mem J.positive_charge J.subextremal)
    (hot_mem J'.positive_charge J'.subextremal) (h.2.trans h'.2.symm)
  subst X
  have t:0<z*RN.pressure Q r := by unfold RN.pressure; have :=zero_lt_one.trans p; positivity
  exact ⟨rfl,(radius_from_pressure J.positive_radius t P J.pressure_ratio).trans
    (radius_from_pressure J'.positive_radius t P J'.pressure_ratio).symm⟩

theorem front_iff_intensive_balance {Q r z P R : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (p : 1<z)
    (pp : 0<P) (Rp : 0<R) (Hot : P^2<3) :
    JumpSolution Q r z P R ↔ RN.pressure P R=z*RN.pressure Q r ∧
      RN.numberDensity P R^2=densityRatioSq z*RN.numberDensity Q r^2 := by
  constructor
  · intro J; exact ⟨J.pressure_ratio,(composition_of_jump rp p J).1⟩
  · rintro ⟨a,b⟩
    obtain ⟨X,S,_,_,J⟩:=exact_compression qp rp hot p
    have zp:=zero_lt_one.trans p
    have t:0<RN.pressure Q r := by unfold RN.pressure; positivity
    have h:horizonComposition P=horizonComposition Q*compositionLoss z := by
      rw [←eos_composition Rp P,←eos_composition rp Q,a]
      exact composition_jump zp t ((conserved_carriers zp).mpr b)
    have eq:=composition_strict.injOn (hot_mem pp Hot) (hot_mem J.positive_charge J.subextremal)
      (h.trans (composition_of_jump rp p J).2.symm)
    subst X
    have re: R=S := (radius_from_pressure Rp (mul_pos zp t) P a).trans
      (radius_from_pressure J.positive_radius (mul_pos zp t) P J.pressure_ratio).symm
    simpa only [re] using J

/-- The two pressures and densities are *read from oscillator spectra*.
The sum rules eliminate all external estimates of the charge units and
Hawking temperatures inside the data reductions. -/
theorem shock_spectroscopy {Q r z P R K L : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (p : 1<z)
    (pp : 0<P) (Rp : 0<R) (Hot : P^2<3) (k : K≠0) (l : L≠0) :
    JumpSolution Q r z P R ↔
      pressureReading L (dimensionalAxis Hot R L)=z*pressureReading K (dimensionalAxis hot r K) ∧
      densityReading L (dimensionalAxis Hot R L)^2=densityRatioSq z*densityReading K (dimensionalAxis hot r K)^2 := by
  obtain ⟨t,u⟩:=one_point_readback qp rp hot k
  obtain ⟨T,U⟩:=one_point_readback pp Rp Hot l
  rw [t,u,T,U]; exact front_iff_intensive_balance qp rp hot p pp Rp Hot

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
