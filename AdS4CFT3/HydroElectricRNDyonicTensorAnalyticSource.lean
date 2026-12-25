import AdS4CFT3.HydroElectricRNDyonicTensorAllFrequencyEnvelope
import AdS4CFT3.HydroElectricRNDyonicTensorDirichletDictionary
import AdS4CFT3.ThermalHairJostAnalyticSeed
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-!
# Holomorphic true Dirichlet data on the open causal half-plane

At finite radius the global horizon seed is holomorphic by the
parameter-dependent Jost construction. The all-frequency explicit O(1/r)
cutoff error is uniform on every bounded causal window, so the true
boundary source is holomorphic too. It is nonzero throughout Re z≤0.
Consequently the radial field and its derivative after *actual unit
Dirichlet normalization* are holomorphic on the open causal half-plane.
This step does not infer holomorphy from pole exclusion alone.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open AdS4CFT3.Scalar.Thermal UV

def incoming {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (z:ℂ):ℝ→ℂ:=
  Jost.selected (jost_background hp hot) 1 (-z)
def infinitySource {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (z:ℂ):ℂ:=
  limUnder atTop (incoming hp hot z)

theorem incoming_spec {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (causal:z.re≤0):
    seed h n b z (incoming hp hot z) ∧ingoing h (incoming hp hot z) ∧
      shell h n b z (incoming hp hot z) ∧Tendsto (incoming hp hot z) atTop (𝓝 (infinitySource hp hot z)):=by
  have side:0≤(-z).re:=by simpa using neg_nonneg.mpr causal
  obtain ⟨E,M⟩:=Jost.selected_spec (jost_background hp hot) 1 side
  have D:=E.regular_derivative (jost_background hp hot) side
  have jet:=hasDerivWithinAt_Ici_of_tendsto_deriv (fun r (R:r∈Ioi h)=>(M.field r R).differentiableWithinAt)
    (E.continuous.continuousWithinAt (x:=h) (s:=Ioi h)) self_mem_nhdsWithin D
  have S:=jost_shell hp hot M
  exact ⟨E,⟨E.continuous.continuousWithinAt,_,jet,D⟩,S,tendsto_nhds_limUnder (source_exists hp S)⟩

theorem infinity_source_ne {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (causal:z.re≤0):
    infinitySource hp hot z≠0:=by
  obtain ⟨E,I,S,L⟩:=incoming_spec hp hot causal
  intro zero;rw [zero] at L
  have Q:Tendsto (incoming hp hot z) (𝓝[>]h) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have right:∀ᶠr:ℝ in 𝓝[>]h,h<r:=self_mem_nhdsWithin
  obtain ⟨r,R,nz⟩:=(right.and (Q.eventually_ne one_ne_zero)).exists
  exact no_closed_mode hp hot causal ⟨_,I,S,L,r,R,nz⟩

theorem source_uniform_on {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (R:ℝ):
    TendstoUniformlyOn (fun r z=>incoming hp hot z r) (infinitySource hp hot) atTop
      {z:ℂ|z.re≤0 ∧‖z‖≤R}:=by
  let K:=2/coercivity h n b*R*globalCap h n b R
  have rate:Tendsto (fun r:ℝ=>K/r) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul K
  rw [Metric.tendstoUniformlyOn_iff]
  intro e ep;filter_upwards [eventually_gt_atTop h,rate.eventually_lt_const ep] with r hr cap
  intro z Z;obtain ⟨seed,_,_,L⟩:=incoming_spec hp hot Z.1
  rw [dist_eq_norm]
  exact (compact_source_error hp hot Z.1 seed Z.2 hr L).trans_lt cap

theorem incoming_hol {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (side:z.re<0) (hr:h≤r):
    AnalyticAt ℂ (fun ζ=>incoming hp hot ζ r) z:=by
  have pos:0<(-z).re:=by simpa using neg_pos.mpr side
  exact (Jost.selected_analytic (jost_background hp hot) 1 pos hr).comp (analyticAt_id.neg)

theorem infinity_source_hol {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (side:z.re<0):
    AnalyticAt ℂ (infinitySource hp hot) z:=by
  let R:=‖z‖+1
  let U: Set ℂ:={w|w.re<0 ∧‖w‖<R}
  have op:IsOpen U:=(isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt continuous_norm continuous_const)
  have inside:z∈U:=⟨side,lt_add_one _⟩
  have unif: TendstoUniformlyOn (fun r w=>incoming hp hot w r) (infinitySource hp hot) atTop U:=
    (source_uniform_on hp hot R).mono (fun _ p=>⟨p.1.le,p.2.le⟩)
  have d:∀ᶠr:ℝ in atTop,DifferentiableOn ℂ (fun w=>incoming hp hot w r) U:=
    (eventually_ge_atTop h).mono (fun r hr w hw=>(incoming_hol hp hot hw.1 hr).differentiableAt.differentiableWithinAt)
  exact ((unif.tendstoLocallyUniformlyOn.differentiableOn d op).analyticOnNhd op) z inside

theorem normalized_wave_hol {h n b r:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (side:z.re<0) (hr:h<r):
    AnalyticAt ℂ (fun w=>incoming hp hot w r/infinitySource hp hot w) z ∧
      AnalyticAt ℂ (fun w=>deriv (incoming hp hot w) r/infinitySource hp hot w) z:=by
  have S:=infinity_source_hol hp hot side
  have nz:=infinity_source_ne hp hot side.le
  have d:=Jost.selected_slope_analytic (jost_background hp hot) 1
    (show 0<(-z).re by simpa using neg_pos.mpr side) hr
  exact ⟨(incoming_hol hp hot side hr.le).fun_div S nz,(d.comp analyticAt_id.neg).fun_div S nz⟩
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
