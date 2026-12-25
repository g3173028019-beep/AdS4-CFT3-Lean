import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath

/-! # Genuine moving compact UV path, not merely fixed-radius germs

A finite UV profile is represented on the actual exterior
tail of every sufficiently nearby member of the nonlinear
family. Its terminal therefore is a genuine ordinary
renormalized limit along the physical path. This uniform
moving-tail representation implies the fixed-radius
eventual germs used in the earlier derivative theorems,
and additionally proves the actual pathwise terminal
identification for nearby parameters.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

structure MovingUVProfile (t:ℝ) (rH:ℝ→ℝ) (F:ℝ→ℝ→ℂ) where
  threshold : ℝ
  positive : 0<threshold
  below_one : threshold≤1
  data : PhysicalMovingProfilePath t
  represents : ∀ᶠ s in 𝓝 t,∀r>rH s,physicalArealCompactCoordinate (rH s) r∈Ioo (0:ℝ) threshold→
    F s r=data.path s (movingPhysicalCompactCoordinate rH s r)

theorem moving_uv_fixed_radius_eventually
    {t ε:ℝ} {rH:ℝ→ℝ} (D:ContinuousAt rH t) (Rp:0<rH t) (ep:0<ε):
    ∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,rH s<r∧physicalArealCompactCoordinate (rH s) r∈Ioo (0:ℝ) ε:=by
  have U:=physicalArealCompact_UV Rp
  have C:=tendsto_nhdsWithin_iff.mp U
  filter_upwards [eventually_gt_atTop (rH t),C.1.eventually (Iio_mem_nhds ep),C.2] with r hr hε up
  have K:ContinuousAt (fun s=>physicalArealCompactCoordinate (rH s) r) t:=(D.div_const r).pow 2
  filter_upwards [D.eventually (Iio_mem_nhds hr),K.eventually (isOpen_Ioo.mem_nhds (show
        physicalArealCompactCoordinate (rH t) r∈Ioo (0:ℝ) ε from ⟨up,hε⟩))] with s hrs H
  exact ⟨hrs,H⟩

namespace MovingUVProfile
variable {t:ℝ} {rH:ℝ→ℝ} {F:ℝ→ℝ→ℂ} (Q:MovingUVProfile t rH F)

theorem fixed_radius_representation (D:ContinuousAt rH t) (Rp:0<rH t):
    ∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,F s r=Q.data.path s (movingPhysicalCompactCoordinate rH s r):=by
  filter_upwards [moving_uv_fixed_radius_eventually D Rp Q.positive] with r H
  filter_upwards [H,Q.represents] with s E J
  exact J r E.1 E.2

theorem actual_moving_uv_terminal_limit (D:ContinuousAt rH t) (Rp:0<rH t):
    ∀ᶠ s in 𝓝 t,Tendsto (F s) atTop (𝓝 (Q.data.terminal s)):=by
  filter_upwards [D.eventually (Ioi_mem_nhds Rp),Q.represents] with s rs H
  have U:=movingPhysicalCompactCoordinate_UV (R:=rH) (t:=s) rs
  apply ((Q.data.path s).continuous.continuousAt.tendsto.comp U).congr'
  have V:=tendsto_nhdsWithin_iff.mp (physicalArealCompact_UV rs)
  filter_upwards [eventually_gt_atTop (rH s),V.1.eventually (Iio_mem_nhds Q.positive),V.2] with r hr hε up
  exact (H r hr ⟨up,hε⟩).symm

end MovingUVProfile

#print axioms MovingUVProfile.actual_moving_uv_terminal_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
