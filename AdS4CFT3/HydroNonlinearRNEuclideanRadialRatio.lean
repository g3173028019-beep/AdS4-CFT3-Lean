import AdS4CFT3.HydroNonlinearRNFifthElectricJet

/-!
# The logarithmic current equation of the actual ingoing radial solution

The fifth-order JJ coefficient requires error control for a radial
Riccati equation. The equation here is an identity on the true ingoing
field wherever its source does not vanish, not an independent WKB ansatz.
-/
noncomputable section
open Complex Set
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN

/-- The RN transfer variable is current / field; multiplying by the
blackening factor is essential in the nonlinear term. -/
theorem true_radial_ratio {a : ℝ} (ha : a<3) {s : ℂ} (hs : 0≤s.re)
    (k m : ℝ) {u : ℝ} (h : u∈Ico (0:ℝ) 1)
    (nz : field ha hs (potential a k m) u≠0) :
    let Y:=field ha hs (potential a k m); let J:=current ha hs (potential a k m)
    HasDerivAt (fun x=>J x/Y x)
      ((2*s*(J u/Y u)+(Planar.f a u:ℂ)*(drive a k m u:ℂ)-(J u/Y u)^2)/(Planar.f a u:ℂ)) u := by
  have F:=actual_wave ha hs (potential a k m)
  apply ((F.dj u h).div (F.dy u h) nz).congr_deriv
  rw [potential_real a k m ⟨h.1,h.2.le⟩]
  unfold drive; field_simp [nz,Axial.fn ha h]; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
