import AdS4CFT3.HydroElectricRNScalarCutoffRates
/-!
# Holographic bulk viscosity of the charged 2+1-dimensional conformal fluid

Work at the time origin in the exact expanding chart, multiply the
cutoff stress by the ordinary r³ factor, and project into its local
energy and pressure eigenvalues. Neither exhibits a term linear in the
expansion θ=2w. This proves ζ=0 from the scalar metric response, not
from simply postulating a traceless flat-space first-order stress tensor.
-/
noncomputable section
set_option maxHeartbeats 275000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Scalar

def energyResponse (U P C r:ℝ) (J:ℝ→ℝ) (e:ℝ):ℝ:=
  2*r^3*(tip U P C r e-(tip U P C r e+2*side U P C r e)+2-
    Intrinsic.einstein (branch U r e) (e*C) (J e) r e 1)

def pressureResponse (U P C r:ℝ) (J:ℝ→ℝ) (e:ℝ):ℝ:=
  -2*r^3*(side U P C r e-(tip U P C r e+2*side U P C r e)+2-
    Intrinsic.einstein (branch U r e) (e*C) (J e) r e 2)

theorem origin_jets (m n w r:ℝ):
    black m n w 0 r=branch (lapse m n r) r w ∧
    chargeScale (mass m w 0) (charge n w 0) r=chargeScale m n r ∧
    lapseR (mass m w 0) (charge n w 0) r=lapseR m n r := by
  simp [black,branch,mass,charge]

theorem stress_scalar_derivatives {r:ℝ} (rp:0<r) (m n:ℝ) (up:0<lapse m n r) (J:ℝ→ℝ):
    HasDerivAt (energyResponse (lapse m n r) (lapseR m n r) (chargeScale m n r) r J) 0 0 ∧
    HasDerivAt (pressureResponse (lapse m n r) (lapseR m n r) (chargeScale m n r) r J) 0 0 := by
  obtain ⟨T,S⟩:=rates_zero rp up (scaling_cancellation rp.ne' m n)
  obtain ⟨Ct,Cs⟩:=curvature_rates_zero rp up (chargeScale m n r) J
  have tr:=T.fun_add (S.const_mul 2)
  constructor
  · apply ((((T.fun_sub tr).add_const 2).fun_sub Ct).const_mul (2*r^3)).congr_deriv;ring
  · apply ((((S.fun_sub tr).add_const 2).fun_sub Cs).const_mul (-2*r^3)).congr_deriv;ring

def zetaReading (m n r:ℝ) (J:ℝ→ℝ):ℝ:=
  -(deriv (pressureResponse (lapse m n r) (lapseR m n r) (chargeScale m n r) r J) 0)/2

theorem physical_lapse {r:ℝ} (rp:0<r) (q h:ℝ):
    lapse ((1+q^2)*h^3) (2*q*h^2) r=Equation.background (q^2) h r := by
  unfold lapse Equation.background Tensor.black;field_simp [rp.ne'] <;>ring

theorem zero_bulk_viscosity {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (J:ℝ→ℝ):
    zetaReading ((1+q^2)*h^3) (2*q*h^2) r J=0 := by
  have rp:=hp.trans hr
  have up:0<lapse ((1+q^2)*h^3) (2*q*h^2) r:=by
    rw [physical_lapse rp];exact Equation.exterior_positive hot hp hr
  unfold zetaReading;rw [(stress_scalar_derivatives rp _ _ up J).2.deriv];norm_num

theorem boundary_bulk_viscosity {q h:ℝ} (hot:q^2<3) (hp:0<h) (J:ℝ→ℝ→ℝ):
    Tendsto (fun r=>zetaReading ((1+q^2)*h^3) (2*q*h^2) r (J r)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr';filter_upwards [eventually_gt_atTop h] with r hr
  exact (zero_bulk_viscosity hot hp hr (J r)).symm

/-- Isotropic adiabatic expansion does not heat or generate charge:
equilibrium horizon entropy and charge in a comoving cell are constant. -/
theorem comoving_conservation (m n h w t:ℝ):
    scale w t^3*mass m w t=m ∧ scale w t^2*charge n w t=n ∧
    scale w t^2*(4*Real.pi*(horizon h w t)^2)=4*Real.pi*h^2:=by
  have sp:=(scale_pos w t).ne'
  unfold mass charge horizon;refine ⟨?_,?_,?_⟩ <;>field_simp [sp] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Scalar
