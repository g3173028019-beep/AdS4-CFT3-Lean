import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalScaledUV
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticEFMaxwell
/-!
# Physical static longitudinal potential and density limits

The static polar throat class can have singular ordinary
horizon derivative, but the genuine AdS boundary values and
radial density require only its actual exterior invariants
and UV continuity. At s=0 the normalized physical scalar
potential is z/K and the normalized density is minus the
canonical charge, with its complete local metric correction.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat ExtremalAxial

def actualScaledStaticAt (F:ExtremePhysicalFamily) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):ℂ:=
  ((extremeEFInput F 0 ψ ψd v vd).output u).gaugeV/(F.μ:ℂ)

theorem actual_scaled_static_longitudinal_UV (F:ExtremePhysicalFamily)
    {ψ ψd v vd:ℝ→ℂ} (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    {h z:ℂ} {M:MetricSources} {N:NormalCoefficients}
    (B:CoupledUV 3 F.K F.μ 0 h z M N ψ ψd v vd):
    Tendsto (actualScaledStaticAt F ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 (z/(F.K:ℂ)))∧
    Tendsto (actualScaledLongDensity F 0 ψ ψd v vd) (𝓝[>](0:ℝ))
      (𝓝 (-extremalChargeReadout F.K F.μ M N)):=by
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μ0.ne'
  have k0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  constructor
  · have H:=(ext_actual_long_gaugeV_limit_of_cont F L.psiC L.psiSlopeC L.vC L.vSlopeC B).div_const (F.μ:ℂ)
    have e:(F.μ:ℂ)*z/(F.K:ℂ)/(F.μ:ℂ)=z/(F.K:ℂ):=by field_simp [n0,k0]
    rw [e] at H
    exact H
  · have H:=((axial_static_uv_cont L.vC).div_const (F.K:ℂ)).div_const (F.μ:ℂ)
    have v0:v 0= -(F.μ:ℂ)*(F.K:ℂ)*extremalChargeReadout F.K F.μ M N:=by
      rw [B.densityReadout]
      unfold extremalChargeReadout
      field_simp [n0] <;>norm_num <;>ring
    have E: (-(F.μ:ℂ)*(F.K:ℂ)*extremalChargeReadout F.K F.μ M N)/(F.K:ℂ)/(F.μ:ℂ)=
      -extremalChargeReadout F.K F.μ M N:=by field_simp [n0,k0] <;>ring
    rw [v0,E] at H
    apply H.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    unfold actualScaledLongDensity
    rw [static_EFDensity_eq F L U]
    simp [efDensityMatrix] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
