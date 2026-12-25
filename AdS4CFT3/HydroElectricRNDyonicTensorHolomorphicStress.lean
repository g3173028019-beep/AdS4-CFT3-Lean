import AdS4CFT3.HydroElectricRNDyonicTensorUniformResidual
import AdS4CFT3.HydroElectricRNDyonicTensorCausalExistence
/-!
# The physical dyonic retarded stress is holomorphic, not only pole-free

The true normalizable coefficient is the locally uniform limit of
holomorphic subtracted canonical currents. Combine it with the equally
holomorphic source and the finite intrinsic EF correction z³s. Division
by the true nonzero source identifies that analytic function with the
actual unique unit-strain retarded stress. No boundary analyticity,
normal-family assumption or QFT causal-dispersion postulate is supplied.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open UV

theorem coefficient_uniform {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {W:Set ℂ} (K:IsCompact W)
    (U:∀z∈W,z.re<0):
    TendstoUniformlyOn (fun r z=>remCurrent hp hot z r) (stressCoefficient hp hot) atTop W:=by
  obtain ⟨M,m,B⟩:=compact_current_power hp hot K U
  have p:Tendsto (fun r:ℝ=>r^(-(1/2:ℝ))) atTop (𝓝 0):=tendsto_rpow_neg_atTop (by norm_num)
  have l:=p.const_mul M;rw [mul_zero] at l
  rw [Metric.tendstoUniformlyOn_iff]
  intro e ep;filter_upwards [B,l.eventually_lt_const ep] with r R bound
  intro z Z;rw [dist_eq_norm,norm_sub_rev];exact (R z Z).trans_lt bound

theorem coefficient_hol {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (side:z.re<0):
    AnalyticAt ℂ (stressCoefficient hp hot) z:=by
  let D:Set ℂ:={u|u.re<0}
  have openD:IsOpen D:=isOpen_lt Complex.continuous_re continuous_const
  obtain ⟨δ,pos,ball⟩:=Metric.mem_nhds_iff.mp (openD.mem_nhds (show z∈D from side))
  let ρ:=δ/2
  have hρ:0<ρ:=half_pos pos
  let K:=Metric.closedBall z ρ
  let V:=Metric.ball z ρ
  have sub:K⊆D:=(Metric.closedBall_subset_ball (by dsimp [ρ];linarith : ρ<δ)).trans ball
  have win:V⊆K:=Metric.ball_subset_closedBall
  have u: TendstoUniformlyOn (fun r w=>remCurrent hp hot w r) (stressCoefficient hp hot) atTop V:=
    (coefficient_uniform hp hot (isCompact_closedBall z ρ) (fun w W=>sub W)).mono win
  have d:∀ᶠr:ℝ in atTop,DifferentiableOn ℂ (fun w=>remCurrent hp hot w r) V:=
    (eventually_gt_atTop h).mono (fun r hr w W=>(current_hol hp hot (sub (win W)) hr).differentiableAt.differentiableWithinAt)
  have H:=u.tendstoLocallyUniformlyOn.differentiableOn d Metric.isOpen_ball
  exact H.analyticOnNhd Metric.isOpen_ball z (Metric.mem_ball_self hρ)

def green {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (z:ℂ):ℂ:=
  (stressCoefficient hp hot z+z^3*infinitySource hp hot z)/infinitySource hp hot z

theorem green_holomorphic {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    AnalyticOnNhd ℂ (green hp hot) {z:ℂ|z.re<0}:=by
  intro z Z;have s:=infinity_source_hol hp hot Z
  have idZ:AnalyticAt ℂ (fun z:ℂ=>z) z:=analyticAt_id
  exact ((coefficient_hol hp hot Z).fun_add ((idZ.pow 3).fun_mul s)).fun_div s (infinity_source_ne hp hot Z.le)

theorem green_is_response {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) {z:ℂ} (side:z.re≤0) (s T:ℂ):
    response h n b z s T ↔ T=s*green hp hot z:=by
  let H:=incoming hp hot z;let v:=infinitySource hp hot z;let A:=stressCoefficient hp hot z
  obtain ⟨_,I,S,L⟩:=incoming_spec hp hot side
  obtain ⟨F,P,D,R⟩:=renormalized_stress hp S L
  have j:=current_tends hp hot side
  have V:=slope_limit j
  have eq:A=F:=tendsto_nhds_unique V D
  obtain ⟨G,g⟩:=causal_solution hp hot side
  have actual:response h n b z v (F+z^3*v):=⟨H,I,S,L,measured_conversion P R⟩
  have a: F+z^3*v=v*G:=(g _ _).mp actual
  have nz:v≠0:=infinity_source_ne hp hot side
  have e:green hp hot z=G:=by change (A+z^3*v)/v=G;rw [eq];apply (div_eq_iff nz).mpr;simpa only [mul_comm G v] using a
  rw [e];exact g s T

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
