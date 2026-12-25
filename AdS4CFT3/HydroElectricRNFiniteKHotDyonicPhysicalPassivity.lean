import AdS4CFT3.HydroElectricRNFiniteKHotDyonicAnalyticPhysicalMatrix
import AdS4CFT3.HydroElectricRNFiniteKHotDyonicPowerCore
/-!
# Genuine hot dyonic electromagnetic passivity in the full physical bulk

The unified potential-coordinate source graph implies the
actual electric-source response at every nonzero causal s.
At fixed zero metric sources, the real Hermitian quadratic
power is strictly positive for every nonzero applied pair,
while the same true horizon-regular covariant bulk profile
has the prescribed electric/current UV limits. This is the
complete two-source passivity, valid at all magnetic angles.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat ExtremalLab DyonicBulk

/-- This is the same analytic output vector whose actual bulk
realization is `hot_lab_physical_curve_actual`; no second
existence assertion or independent response is needed. -/
theorem actual_hot_dyonic_strict_passivity (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) {atLab ay:ℂ} (src:atLab≠0∨ay≠0):
    let R:=hotLabPhysicalCurve F c b 0 0 atLab ay s
    0<physicalWork (F.spatialWave*atLab) (-s*ay) (-s/F.spatialWave*R.density) R.current:=by
  let k:=F.μ*F.q
  let L:=hotLCurve F s
  let U:=hotUCurve F s
  let V:=hotVCurve F s
  let Z:=hotZCurve F s
  let R:=hotLabPhysicalCurve F c b 0 0 atLab ay s
  change 0<physicalWork (F.spatialWave*atLab) (-s*ay) (-s/F.spatialWave*R.density) R.current
  have hk:k≠0:=mul_ne_zero F.μpos.ne' F.q0
  have d:labDen L U c b≠0:=hot_den_curve_nonzero F angle S
  obtain ⟨J,K,_,_⟩:=ext_static_dual_normal_readout (v:=V) (z:=Z) (w:=0) (t:=0) (m:=0) (n:=0) hk d angle 0 0 atLab ay
  have A:R.density=extStaticLabDensity k L U V Z c b 0 0 atLab ay:=J
  have B:R.current=extStaticLabCurrent k L U V Z c b 0 0 atLab ay:=K
  have lp:0<(-s*L).re:=by
    change 0<(-s*hotLCurve F s).re
    rw [(hot_physical_curves_actual F S).1]
    exact (hot_nonzero_causal_positive F S s0).1
  have up:0<(U/(-s)).re:=by
    change 0<(hotUCurve F s/(-s)).re
    rw [(hot_physical_curves_actual F S).2.1]
    exact (hot_nonzero_causal_positive F S s0).2
  have qE:F.spatialWave=I*(k:ℂ):=physical_hot_wave F
  rw [A,B,qE]
  exact potential_graph_strict_power (v:=V) (z:=Z) hk s0 lp up angle d src

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
