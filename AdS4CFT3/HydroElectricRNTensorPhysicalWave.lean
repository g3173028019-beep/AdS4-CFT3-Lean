import AdS4CFT3.HydroElectricRNTensorRadialWave
import AdS4CFT3.HydroElectricRNTimeTensorEquation
/-! # Restoration of the actual areal tensor equation from the compact complex wave
The compact profile is pulled back by u=h/r; its physical radial derivative
is used both in the canonical momentum and in the original ingoing Einstein
equation. This is independent of the neutral closed-form evaluation.
-/
noncomputable section
set_option maxHeartbeats 270000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Dimensional
open Kernel Germ Radial

def bulkField {a:ℝ} (hot:a<3) (h:ℝ) (lam:ℂ) (r:ℝ):ℂ:=
  field (slope hot (lam/(h:ℂ))) (lam/(h:ℂ)) (h/r)

def momentum {a:ℝ} (hot:a<3) (h:ℝ) (lam:ℂ) (r:ℝ):ℂ:=
  (r:ℂ)^2*(Equation.background a h r:ℂ)*deriv (bulkField hot h lam) r

theorem compact_derivative {r:ℝ} (rn:r≠0) (h:ℝ):HasDerivAt (fun t:ℝ=>h/t) (-h/r^2) r := by
  apply ((hasDerivAt_const r h).fun_div (hasDerivAt_id' r) rn).congr_deriv;ring

theorem bulk_derivative {a:ℝ} (hot:a<3) {h r:ℝ} (rn:r≠0) (lam:ℂ):
    let l:=lam/(h:ℂ);let V:=slope hot l
    HasDerivAt (bulkField hot h lam) ((-(h:ℂ)/(r:ℂ)^2)*velocity V l (h/r)) r := by
  have D:=(field_derivative (slope hot (lam/(h:ℂ))) (lam/(h:ℂ)) (h/r)).scomp r (compact_derivative rn h)
  apply D.congr_deriv;rw [Complex.real_smul];push_cast;ring

theorem momentum_quotient {a:ℝ} (hot:a<3) {h r:ℝ} (hn:h≠0) (rn:r≠0) (lam:ℂ):
    let l:=lam/(h:ℂ);let V:=slope hot l
    momentum hot h lam r= -(h:ℂ)^3*Radial.flux a V l (h/r) := by
  let l:=lam/(h:ℂ);let V:=slope hot l
  unfold momentum;rw [(bulk_derivative hot rn lam).deriv];unfold Equation.background Radial.flux
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr hn,Complex.ofReal_ne_zero.mpr rn] <;>ring

theorem physical_ingoing_equation {a:ℝ} (hot:a<3) {h r:ℝ} (hp:0<h) (hr:h<r) (lam:ℂ)
    (un:IsUnit (S hot (lam/(h:ℂ)))) :
    HasDerivAt (momentum hot h lam)
      (-lam*(2*(r:ℂ)^2*deriv (bulkField hot h lam) r+2*(r:ℂ)*bulkField hot h lam r)) r := by
  let l:=lam/(h:ℂ);let V:=slope hot l;let u:=h/r
  have rp:=hp.trans hr;have hu:u∈Ioo (0:ℝ) 1:=⟨div_pos hp rp,(div_lt_one rp).mpr hr⟩
  have D:=((ingoing_radial_equation hot un hu).scomp r (compact_derivative rp.ne' h)).const_mul (-(h:ℂ)^3)
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · rw [(bulk_derivative hot rp.ne' lam).deriv,Complex.real_smul]
    change -(h:ℂ)^3*(((-h/r^2:ℝ):ℂ)*(2*l*(velocity V l u/(u:ℂ)^2-field V l u/(u:ℂ)^3)))=
      -lam*(2*(r:ℂ)^2*(-(h:ℂ)/(r:ℂ)^2*velocity V l u)+2*(r:ℂ)*field V l u)
    unfold u l;push_cast;field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr rp.ne'];ring
  · filter_upwards [Ioi_mem_nhds hr] with t ht;exact momentum_quotient hot hp.ne' (hp.trans ht).ne' lam

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Dimensional
