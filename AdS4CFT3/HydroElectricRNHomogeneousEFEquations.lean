import AdS4CFT3.HydroElectricRNHomogeneousEFTemporalEquation
import AdS4CFT3.HydroElectricRNHomogeneousEFShearEquation
/-! Exact homogeneous nonzero-frequency vector constraint. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
open EFCovariant

/-- Exact radial Einstein constraint at nonzero homogeneous
frequency. Unlike the finite-momentum gauge readout this uses
only the physical coupled vector fields. -/
theorem vector_constraint (b:Background) (s:ℂ) (e d dd:Fields)
    (a0:b.a≠0) (x0:b.x≠0) (s0:s≠0) (F:RNBlackeningIdentity b)
    (U:residual b s e d dd 1 2=0) (V:residual b s e d dd 0 2=0):
    d.B=4*b.x^2*e.L:=by
  rw [residual_uz b s e d dd a0 x0] at U
  rw [residual_vz b s e d dd a0 x0 F,U,mul_zero,zero_add] at V
  exact sub_eq_zero.mp ((mul_eq_zero.mp V).resolve_left (div_ne_zero s0 (by norm_num)))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
