import AdS4CFT3.HydroElectricRNDyonicFixedSourceEnergy
import AdS4CFT3.HydroElectricRNDyonicPhysicalSourceUnits
/-!
# The fixed-source energy in the actual Fourier and Maxwell units

The calibration constants of the source-matrix theorem are eliminated.
Take the purely electric representative with μ_EJL²=3/5, q=k/μ_EJL,
w=ω/μ_EJL, s=−iω. Its ν, current conversion and metric contact are
the actual EJL ones. Thus the canonical detector has γ=1 at *all*
charge angles, even when the laboratory chemical potential is zero.
Either branch k=±√K gives the same energy readout.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
open Longitudinal Longitudinal.Orientation Longitudinal.Collision Longitudinal.LabUnits
open PolarDuality.FiniteK

def labFrequency (mu:ℝ) (p:Param):ℂ:=I*S p/(mu:ℂ)
def coefficientRows (mu:ℝ) (q:ℂ) (p:Param):Readout:=
  let a:ℂ:=3/5;let w:=labFrequency mu p;let v:=nu a mu
  let d:=src ((chart 1).x p)
  calibrated (num ((chart 1).x p) a (K p) v C) d
    (Ward.energyUnits (source a mu q) (current q w) (contact mu (K p) q w))

def schurEnergy (mu:ℝ) (q:ℂ) (c s:ℝ) (p:Param):ℂ:=
  let d:=src ((chart 1).x p)
  let R:=coefficientRows mu q p
  R.energyMetric/d-(s:ℂ)^2*(R.energyElectric/d)*U p*(R.densityMetric/d)/
    den (R.densityElectric/d) (U p) c s

lemma frequency_phase {mu:ℝ} (m:mu≠0) (p:Param):phase mu (labFrequency mu p)=S p:=by
  unfold phase labFrequency;field_simp [Complex.ofReal_ne_zero.mpr m]
  linear_combination (norm:=ring) -(S p)*I_sq

/-- Both source conversions and the density–metric contact have been
derived already. No independent Ward scale or free ratio is assumed in
the measured Green function. Away from vanishing source divisors this
is the fixed-electromagnetic-Dirichlet response of the stress tensor. -/
theorem schur_measured {mu:ℝ} (representative:mu^2=3/5) (q:ℂ) (c s:ℝ) (p:Param)
    (k0:K p≠0) (q0:q≠0) (regular:src ((chart 1).x p)≠0)
    (lab:(detector 1 c s p).2≠0):
    schurEnergy mu q c s p=(detector 1 c s p).1/(detector 1 c s p).2:=by
  have a0:(0:ℝ)<3/5:=by norm_num
  obtain ⟨m,g⟩:=LabUnits.representative a0 representative
  obtain ⟨em,ward,rho,n,_⟩:=full_calibration a0 m q0 k0 (labFrequency mu p)
  rw [g,frequency_phase m] at em
  have ac:((3/5:ℝ):ℂ)=3/5:=by norm_num
  rw [ac] at em ward rho n
  exact physical_readout (p:=p) (γ:=1) (ν:=nu (3/5) mu) (ρ:=(mu:ℂ))
    (α:=source (3/5) mu q) (β:=current q (labFrequency mu p))
    (contact:=contact mu (K p) q (labFrequency mu p)) k0 n rho ward em c s regular lab

theorem both_branches {mu:ℝ} (rep:mu^2=3/5) {k:ℂ} (p:Param)
    (momentum:k^2=K p) (kn:K p≠0) (c s:ℝ) (rows:src ((chart 1).x p)≠0)
    (lab:(detector 1 c s p).2≠0):
    schurEnergy mu (k/(mu:ℂ)) c s p=schurEnergy mu (-k/(mu:ℂ)) c s p:=by
  have m:=Complex.ofReal_ne_zero.mpr (LabUnits.representative (by norm_num : (0:ℝ)<3/5) rep).1
  have k0:k≠0:=by intro z;rw [z,zero_pow (by decide : 2≠0)] at momentum;exact kn momentum.symm
  rw [schur_measured rep _ _ _ _ kn (div_ne_zero k0 m) rows lab,
    schur_measured rep _ _ _ _ kn (div_ne_zero (neg_ne_zero.mpr k0) m) rows lab]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
