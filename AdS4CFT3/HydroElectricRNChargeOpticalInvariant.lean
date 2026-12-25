import AdS4CFT3.HydroElectricRNAllMomentumCrossing
import AdS4CFT3.HydroElectricRNRelativisticSubtraction

/-!
# A kinematically stripped invariant of the RN optical data

With force-source conventions held fixed, every real polarization has
the same relative fourth-order matter correction, n²/4, after exact
timelike stripping. A single nonzero diagonal source therefore measures
unsigned density from high energy without fitting a momentum-dependent
fourth-order baseline or knowing the pressure in advance.
-/
noncomputable section
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand ElectricJet

theorem stripped_force_tail {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (u v : Source) :
    let U:=physicalContinuum (1/β) K u v
    Tendsto (fun ω:ℝ=>ω^4*(Transfer.timelike K ω*(ω*(forceSpectrum β α K u v ω).im)-U)) atTop
      (𝓝 ((stateDensity β α)^2*U/4)) := by
  apply Transfer.stripped_coefficient
  exact Transfer.absorbed_limit (force_fifth bp ap kn u v)

theorem normalized_matter_coefficient {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0)
    {u : Source} (un : u≠0) :
    let U:=physicalContinuum (1/β) K u u
    Tendsto (fun ω:ℝ=>ω^4*(Transfer.timelike K ω*(ω*(forceSpectrum β α K u u ω).im)/U-1))
      atTop (𝓝 ((stateDensity β α)^2/4)) := by
  let U:=physicalContinuum (1/β) K u u; have n:U≠0 := (physical_continuum_positive bp kn un).ne'
  have h:=(stripped_force_tail bp ap kn u u).div_const U
  let A:=fun ω:ℝ=>Transfer.timelike K ω*(ω*(forceSpectrum β α K u u ω).im)
  change Tendsto (fun ω:ℝ=>ω^4*(A ω-U)/U) atTop (𝓝 ((stateDensity β α)^2*U/4/U)) at h
  change Tendsto (fun ω:ℝ=>ω^4*(A ω/U-1)) atTop (𝓝 ((stateDensity β α)^2/4))
  rw [show (stateDensity β α)^2*U/4/U=(stateDensity β α)^2/4 by field_simp [n]] at h
  apply h.congr; intro ω;field_simp [n]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
