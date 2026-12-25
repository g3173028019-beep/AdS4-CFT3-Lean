import AdS4CFT3.ThermalHairJostUniformUV
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphy of the two transfer constants on an open spectral window

The hypotheses concern the radial generator, a common integrable
coefficient bound, and holomorphy at finite radii. No regularity
of the unknown asymptotic scattering data is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory
open scoped Topology

variable {a : ℝ} {Ω : Set ℂ} {A B Y J : ℂ→ℝ→ℂ} {cap : ℝ→ℝ}

theorem holomorphic_transfer_constants (O : IsOpen Ω) {v : ℂ} (v0 : v∈Ω)
    (F : ∀ z∈Ω,Transfer a (A z) (B z) (Y z) (J z))
    (C0 : ∀ x,0≤cap x) (CI : IntegrableOn cap (Ioi a))
    (M : ∀ z∈Ω,∀ x,a<x → coeffCap (A z) (B z) x≤cap x)
    (D : ∀ r,a<r → DifferentiableOn ℂ (fun z=>state (Y z) (J z) r) Ω) :
    AnalyticAt ℂ (fun z=>(limUnder atTop (Y z),limUnder atTop (J z))) v := by
  have T:Tendsto (fun d : ℝ=>∫x in Ioi d,cap x) atTop (𝓝 0):=tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨d,ad,half⟩:=((eventually_gt_atTop a).and (T.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  let P:=fun z=>state (Y z) (J z) d
  let K:=‖P v‖+1
  have b:‖P v‖<K:=lt_add_one _
  have V:ContinuousAt P v:=((D d ad).continuousOn v v0).continuousAt (O.mem_nhds v0)
  have capN:∀ᶠ z in 𝓝 v,‖P z‖<K:=V.norm (Iio_mem_nhds b)
  obtain ⟨r,rp,ball⟩:=Metric.mem_nhds_iff.mp (show Ω ∩ {z | ‖P z‖ < K} ∈ 𝓝 v from inter_mem (O.mem_nhds v0) capN)
  have sub:Metric.ball v r⊆Ω:=fun z hz=>(ball hz).1
  have base:∀ z∈Metric.ball v r,‖P z‖≤K:=fun z hz=>(ball hz).2.le
  have u:=transfer_uniform_uv (fun z hz=>F z (sub hz)) ad C0 (CI.mono_set (Ioi_subset_Ioi ad.le))
    (fun z hz x p=>M z (sub hz) x (ad.trans p)) half.le base
  have diff:=u.tendstoLocallyUniformlyOn.differentiableOn
    ((eventually_gt_atTop a).mono (fun s e=>(D s e).mono sub)) Metric.isOpen_ball
  exact (diff.analyticOnNhd Metric.isOpen_ball) v (Metric.mem_ball_self rp)

#print axioms holomorphic_transfer_constants
end AdS4CFT3.Scalar.Thermal.Jost
