import AdS4CFT3.HydroNonlinearRNSpectralTomography

/-!
# Exact unsubtracted differences between finite-bias plasma spectra

At the same physical temperature and fixed nonzero physical momentum
the continuum levels coincide for *all* sources. Therefore the finite
difference of first absorption moments is absolutely integrable without
subtracting anything inside either measured spectrum beforehand.
The current-current moment is an exact redistribution sum rule.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

def forceSpectrum (β α K : ℝ) : Spectrum :=
  dimensionalAxis (admissible_chart α) (chartRadius β α) K

theorem chart_temperature {β : ℝ} (bp : 0<β) (α : ℝ) :
    RN.horizonTemp (chartCharge α) (chartRadius β α)=1/β := by
  have e:(1/RN.horizonTemp (chartCharge α) (chartRadius β α))=β := (force_at_chart bp α).1
  simpa only [one_div,inv_inv] using congrArg (fun t:ℝ=>t⁻¹) e

theorem chart_pressure {β : ℝ} (bp : 0<β) (α : ℝ) :
    RN.pressure (chartCharge α) (chartRadius β α)=reducedMassieu α/β^3 := by
  have e:=force_energy bp α; unfold Grand.energy at e
  field_simp [bp.ne'] at e ⊢; linarith

theorem force_sum {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (u v : Source) :
    let F:=forceSpectrum β α K
    Integrable (fun ω:ℝ=>ω*(F u v ω).im-physicalContinuum (1/β) K u v) ∧
    (∫ω:ℝ,ω*(F u v ω).im-physicalContinuum (1/β) K u v)=
    Real.pi*physicalSubleading (1/β) (reducedMassieu α/β^3) (charge1 α/β^2) K u v := by
  have e:=dimensional_sum (r:=chartRadius β α) (charge_positive ap) (div_pos (radius_positive α) bp) (admissible_chart α) kn u v
  change Integrable (dimensionalRemainder (admissible_chart α) (chartRadius β α) K u v) ∧ _ at e
  unfold dimensionalRemainder at e
  rw [chart_temperature bp,chart_pressure bp,force_density bp] at e
  exact e

def difference (β α α' K : ℝ) (u v : Source) (ω : ℝ) :=
  ω*((forceSpectrum β α' K u v ω).im-(forceSpectrum β α K u v ω).im)

theorem difference_sum {β α α' K : ℝ} (bp : 0<β) (ap : 0<α) (a'p : 0<α') (kn : K≠0) (u v : Source) :
    Integrable (difference β α α' K u v) ∧
    (∫ω:ℝ,difference β α α' K u v ω)=Real.pi*(1/β)*K^2*
      (3*(reducedMassieu α'-reducedMassieu α)/β^3*u.1*v.1+
      (charge1 α'-charge1 α)/β^2*(u.1*v.2+u.2*v.1)) := by
  let F:=fun a ω:ℝ=>ω*(forceSpectrum β a K u v ω).im-physicalContinuum (1/β) K u v
  obtain ⟨I,E⟩:=force_sum bp ap kn u v
  obtain ⟨J,H⟩:=force_sum bp a'p kn u v
  have e:difference β α α' K u v=fun ω=>F α' ω-F α ω := by
    funext ω; unfold difference F; ring
  rw [e]; refine ⟨J.sub I,?_⟩
  rw [integral_sub J I]
  change (∫ω:ℝ,F α ω)=_ at E; change (∫ω:ℝ,F α' ω)=_ at H
  rw [E,H]; unfold physicalSubleading; ring

/-- Positive and negative changes in the current oscillator strength
must balance even for a finite displacement of the charged background. -/
theorem current_redistribution {β α α' K : ℝ} (bp : 0<β) (ap : 0<α) (a'p : 0<α') (kn : K≠0) :
    Integrable (difference β α α' K electricSource electricSource) ∧
    (∫ω:ℝ,difference β α α' K electricSource electricSource ω)=0 := by
  obtain ⟨I,H⟩:=difference_sum bp ap a'p kn electricSource electricSource
  exact ⟨I,by simpa [electricSource] using H⟩

/-- Differentiation is performed after the genuinely unregulated
difference sum. No interchange between an integral and a derivative
of the RN boundary wave is assumed. -/
theorem soft_electric_sum {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (u v : Source) :
    HasDerivAt (fun s:ℝ=>∫ω:ℝ,difference β α (α+s) K u v ω)
      (Real.pi*(1/β)*K^2*(3*charge1 α/β^3*u.1*v.1+
       charge2 α/β^2*(u.1*v.2+u.2*v.1))) 0 := by
  have A:HasDerivAt (fun s:ℝ=>α+s) 1 0 := (hasDerivAt_id' 0).const_add α
  have X:HasDerivAt (fun s:ℝ=>reducedMassieu (α+s)-reducedMassieu α) (charge1 α) 0 := by
    simpa only [add_zero,mul_one,Function.comp_def] using
      (((charge_gradient (α+0)).comp 0 A).sub_const (reducedMassieu α))
  have Y:HasDerivAt (fun s:ℝ=>charge1 (α+s)-charge1 α) (charge2 α) 0 := by
    simpa only [add_zero,mul_one,Function.comp_def] using
      (((charge_second (α+0)).comp 0 A).sub_const (charge1 α))
  have h:=((((((X.const_mul 3).div_const (β^3)).mul_const u.1).mul_const v.1).add
    ((Y.div_const (β^2)).mul_const (u.1*v.2+u.2*v.1))).const_mul (Real.pi*(1/β)*K^2))
  apply h.congr_of_eventuallyEq
  filter_upwards [A.continuousAt.tendsto.eventually_const_lt (by simpa using ap : 0<α+0)] with s hs
  exact (difference_sum bp ap hs kn u v).2

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
