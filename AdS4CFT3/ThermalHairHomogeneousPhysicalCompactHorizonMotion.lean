import AdS4CFT3.ThermalHairHomogeneousLegacyCompactArealWarp

/-! # Actual compact-coordinate horizon is reached from the exterior

For R>0 and r↓R, the compact radial coordinate u=(R/r)²
tends to 1 from below. The genuine continuous compact
profile evaluated at this coordinate therefore tends to its
horizon value. This is the counterpart to the UV end u→0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

def physicalCompactHorizon:PhysicalCompactInterval:=clampedPhysicalCompactCoordinate 1

theorem physicalArealCompact_horizon {R:ℝ} (Rp:0<R):
    Tendsto (physicalArealCompactCoordinate R) (𝓝[>]R) (𝓝[<](1:ℝ)):=by
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=nhdsWithin_le_nhds
  have U: Tendsto (physicalArealCompactCoordinate R) (𝓝[>]R) (𝓝 (1:ℝ)):=by
    change Tendsto (fun r:ℝ=>(R/r)^2) (𝓝[>]R) (𝓝 (1:ℝ))
    simpa only [Pi.div_apply,div_self Rp.ne',one_pow] using
      ((tendsto_const_nhds (x:=R)).div I Rp.ne').pow 2
  refine tendsto_nhdsWithin_iff.mpr ⟨U,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (physicalArealCompact_mem Rp hr).2

theorem movingPhysicalCompactCoordinate_horizon {R:ℝ→ℝ} {t:ℝ} (Rp:0<R t):
    Tendsto (movingPhysicalCompactCoordinate R t) (𝓝[>]R t) (𝓝 physicalCompactHorizon):=
  clampedPhysicalCompactCoordinate_continuous.continuousAt.tendsto.comp
    ((physicalArealCompact_horizon Rp).mono_right nhdsWithin_le_nhds)

theorem physicalArealCompact_motion_over_radial {R δR r:ℝ} (Rp:0<R) (rp:0<r):
    (2*δR/R*physicalArealCompactCoordinate R r)=
      (-δR/R*r)*legacyCompactArealRadial R r:=by
  unfold legacyCompactArealRadial
  field_simp [rp.ne']
  <;> ring

#print axioms physicalArealCompact_horizon
#print axioms physicalArealCompact_motion_over_radial
end AdS4CFT3.Scalar.Thermal.Homogeneous
