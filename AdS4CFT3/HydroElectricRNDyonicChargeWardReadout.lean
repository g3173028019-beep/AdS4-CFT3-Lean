import AdS4CFT3.HydroElectricRNDyonicMovingLaboratoryMap
import AdS4CFT3.HydroElectricRNDyonicCalibratedLaboratoryResponse
/-!
# Two fixed electromagnetic sources at continuously varying total charge

The measured energy response is the Schur complement of the metric,
longitudinal photon and transverse photon rows. The charge-dependent
Ward contact cancels the extra term in the determinant. The metric
scale and Maxwell conversion are calculated from the electric
representative μ²=a; this does not say that the rotated laboratory
state has μ²=a. No continuation across a zero divisor is used here.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation Longitudinal Longitudinal.Orientation Longitudinal.Collision Longitudinal.LabUnits
open PolarDuality.FiniteK

def metricRows (p:Parameters) (nu alpha beta contact:ℂ):Readout:=
  calibrated (num (metric p) (charge p) (mom p) nu (Fold.c p)) (src (metric p))
    (Ward.energyUnits alpha beta contact)
def fixedSources (p:Parameters) (nu alpha beta contact:ℂ) (c s:ℝ):ℂ:=
  let R:=metricRows p nu alpha beta contact;let d:=src (metric p)
  R.energyMetric/d-(s:ℂ)^2*(R.energyElectric/d)*admittance p*(R.densityMetric/d)/
    den (R.densityElectric/d) (admittance p) c s

theorem rotated_row {p:Parameters} (c s:ℝ) (unit:c^2+s^2=1) {γ:ℝ} {ν α β δ ρ:ℂ}
    (k:mom p≠0) (n:ν≠0) (rn:ρ*ν=charge p) (ward:α*δ= -(α*β)*ρ/(2*mom p))
    (em:α*β= -(γ:ℂ)*freq p):
    let N:=num (metric p) (charge p) (mom p) ν (Fold.c p);let d:=src (metric p)
    let U:=Ward.energyUnits α β δ
    rotated (calibrated N d U) (reduced N (minor (metric p) (charge p) (mom p)) U) d
      (admittance p) c s=laboratory γ ((c:ℂ)^2,p):=by
  have s2:(s:ℂ)^2=1-(c:ℂ)^2:=by
    have C:(c:ℂ)^2+(s:ℂ)^2=1:=by exact_mod_cast unit
    linear_combination C
  dsimp only;rw [Ward.canonical_energy k n rn ward,em]
  apply Prod.ext <;>dsimp only [laboratory,Ward.divisors,UX] <;>rw [s2] <;>ring

theorem physical_schur_row {p:Parameters} {γ:ℝ} {ν α β δ ρ:ℂ}
    (k:mom p≠0) (n:ν≠0) (rn:ρ*ν=charge p) (ward:α*δ= -(α*β)*ρ/(2*mom p))
    (em:α*β= -(γ:ℂ)*freq p) (c s:ℝ) (unit:c^2+s^2=1)
    (ordinary:src (metric p)≠0) (lab:(laboratory γ ((c:ℂ)^2,p)).2≠0):
    fixedSources p ν α β δ c s=(laboratory γ ((c:ℂ)^2,p)).1/(laboratory γ ((c:ℂ)^2,p)).2:=by
  have R:=rotated_row (p:=p) c s unit k n rn ward em
  have g:=physical_schur (x:=metric p) (a:=charge p) (C:=Fold.c p) (U:=admittance p)
    (c:=(c:ℂ)) (s:=(s:ℂ)) (Ward.energyUnits α β δ) k n ordinary
  dsimp only at g R;rw [R] at g;exact g lab

def wLab (mu:ℝ) (p:Parameters):ℂ:=I*freq p/(mu:ℂ)
def observed (p:Parameters) (a mu:ℝ) (q:ℂ) (c s:ℝ):ℂ:=
  fixedSources p (nu a mu) (source a mu q) (current q (wLab mu p)) (contact mu (mom p) q (wLab mu p)) c s

theorem calibrated_response {p:Parameters} {a mu:ℝ} (a0:0<a) (param:charge p=(a:ℂ)) (rep:mu^2=a)
    {q:ℂ} (q0:q≠0) (k:mom p≠0) (c s:ℝ) (unit:c^2+s^2=1)
    (ordinary:src (metric p)≠0) (lab:(laboratory 1 ((c:ℂ)^2,p)).2≠0):
    observed p a mu q c s=(laboratory 1 ((c:ℂ)^2,p)).1/(laboratory 1 ((c:ℂ)^2,p)).2:=by
  obtain ⟨m,g⟩:=LabUnits.representative a0 rep
  obtain ⟨em,ward,rho,n,_⟩:=full_calibration a0 m q0 k (wLab mu p)
  have pp:phase mu (wLab mu p)=freq p:=by
    unfold phase wLab;field_simp [Complex.ofReal_ne_zero.mpr m]
    linear_combination (norm:=ring) -(freq p)*I_sq
  rw [g,pp] at em
  exact physical_schur_row (γ:=1) k n (rho.trans param.symm) ward em c s unit ordinary lab

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
