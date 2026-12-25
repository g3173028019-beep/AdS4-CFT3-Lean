import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentPhysicalWard
/-! Simultaneous physical Maxwell traces on actual original covariant Einstein--Maxwell fields. -/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar HotAxial HotShearHydro ComponentCompat

theorem actual_hot_incoherent_all_Maxwell_UV (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (h₀:ℂ):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd∧
      CoupledUV F.a F.K F.μ s (F.h (incoherentMetricRaw h₀) s)
        (F.z (incoherentElectricRaw F h₀) s)
        (incoherentMetricRaw h₀) (F.normal S (incoherentMetricRaw h₀) (incoherentElectricRaw F h₀)) ψ ψd v vd∧
      FullScaledComponentSolution
        (quadProfile (physicalQuadInput F s ψ ψd v vd)
          (boundaryFree (originalBoundaryMetric (incoherentMetricRaw h₀))
            (scaledBoundaryGauge F (incoherentElectricRaw F h₀)))) (Ioo (0:ℝ) 1)∧
      ActualEFDirectOn F s ψ ψd v vd∧
      Tendsto (hotScaledLongElectric F s ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 (incoherentElectricUV F h₀))∧
      Tendsto (hotScaledLongCurrent F s ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 (incoherentCurrentUV F S h₀))∧
      Tendsto (hotScaledLongDensity F s ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 (incoherentDensityUV F S h₀)):=by
  obtain ⟨ψ,ψd,v,vd,L,B,P,_,_,EF⟩:=F.actual_EF_FullCovariant S
    (incoherentMetricRaw h₀) (incoherentElectricRaw F h₀)
  obtain ⟨E,J,N⟩:=actual_hot_scaled_longitudinal_UV F S L B
  have k:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have n:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  have H:= (actual_hot_incoherent_normal_raw F S h₀).2
  have R: F.spatialWave*F.z (incoherentElectricRaw F h₀) s/(F.K:ℂ)=
      incoherentElectricUV F h₀:=by
    rw [incoherent_electricRaw_invariant F s h₀]
    unfold incoherentElectricSource incoherentElectricUV
    field_simp [k,n] <;>ring
  have D:-hotChargeReadout F (incoherentMetricRaw h₀)
      (F.normal S (incoherentMetricRaw h₀) (incoherentElectricRaw F h₀))=
      incoherentDensityUV F S h₀:=by
    rw [H]
    unfold incoherentDensityUV
    ring
  have W:-F.spatialWave*s/(F.K:ℂ)*hotChargeReadout F (incoherentMetricRaw h₀)
      (F.normal S (incoherentMetricRaw h₀) (incoherentElectricRaw F h₀))=
      incoherentCurrentUV F S h₀:=by
    unfold incoherentCurrentUV
    rw [←D]
    ring
  rw [R] at E
  rw [W] at J
  rw [D] at N
  exact ⟨ψ,ψd,v,vd,L,B,P,EF,E,J,N⟩


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
