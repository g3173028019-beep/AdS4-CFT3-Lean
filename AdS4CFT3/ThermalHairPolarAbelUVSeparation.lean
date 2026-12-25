import AdS4CFT3.ThermalHairPolarAbelCutVolume
import AdS4CFT3.ThermalHairPolarAbelPhysicalRay
import AdS4CFT3.ThermalHairPolarSpectralTwoEinsteinColumns

/-!
# All five renormalized observations separate the genuine ordinary Cauchy flow

The normalized transfer matrix between any independent ordinary columns
and their asymptotic (h,j,m,β₁,α) is invertible. The five-dimensional
ambient result is stronger than merely assuming completeness of physical
opposite-frequency witnesses; it is proved before imposing the single
Einstein constraint or selecting a two-dimensional horizon subspace.
It is not nonvanishing of a two-source incoming determinant.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
open Set Filter Complex FiniteTransfer Window UniformBoundary Matrix
open scoped Topology

def observations (U : BoundaryChannels) (z : ℂ) : Cell:=pack (U.h z) (U.j z) (U.m z) (U.beta z) (U.alpha z)

theorem real_cut_limits {a g γ lam : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p) {v : ℂ→Cell} {z : ℂ}
    (j : AnalyticAt ℂ v z) :
    Tendsto (fun r : ℝ=>cut r (r^(3/2:ℝ):ℝ) z (Real.log r) (H.chart.solution γ lam z (v z) r))
      atTop (𝓝 (observations (H.seedChannels γ lam v) z)) := by
  let Y:=H.propagated γ lam v;let U:=H.seedChannels γ lam v
  obtain ⟨ε,ep,c,M,L,ac,W,P⟩:=H.construct_window F γ lam j
  let Ω:=Metric.ball z ε;have hz:z∈Ω:=Metric.mem_ball_self ep
  let T:=ε+‖z‖
  have cap (w : ℂ) (i : w∈Ω):‖w‖≤T:=by
    have d:‖w-z‖<ε:=by simpa only [Ω,Metric.mem_ball,dist_eq_norm] using i
    calc ‖w‖=‖w-z+z‖:=by rw [sub_add_cancel]
    _≤‖w-z‖+‖z‖:=norm_add_le ..
    _≤T:=add_le_add d.le le_rfl
  obtain ⟨d',B,cd,N⟩:=W.metric_window (F.normalized_decay g).1 (Eventually.of_forall fun _=>rfl) T cap
  obtain ⟨mom,shear⟩:=(H.five_counterterm_channels D F (lam:=lam) j).2.self_of_nhds
  have area:=N.area_gain hz
  change Tendsto (fun r : ℝ=>(r:ℂ)*(Y z r 2-U.m z)) atTop (𝓝 0) at area
  change Tendsto (fun r : ℝ=>(r:ℂ)^2*Y z r 1-2*z*(r:ℂ)*U.m z) atTop (𝓝 (U.j z)) at mom
  have j':Tendsto (fun r : ℝ=>(r:ℂ)^2*Y z r 1-2*z*(r:ℂ)*Y z r 2) atTop (𝓝 (U.j z)):=by
    apply (show Tendsto (fun r : ℝ=>((r:ℂ)^2*Y z r 1-2*z*(r:ℂ)*U.m z)-2*z*((r:ℂ)*(Y z r 2-U.m z))) atTop (𝓝 (U.j z)) by
      simpa only [mul_zero,sub_zero] using mom.sub (area.const_mul (2*z))).congr'
    filter_upwards with r;ring
  apply tendsto_pi_nhds.mpr
  intro i;fin_cases i
  · exact shear
  · exact j'
  · exact W.common_metric.has_limit hz
  · exact W.common_value.has_limit hz
  · exact W.common_momentum.has_limit hz

theorem scalar_weight_square {r : ℝ} (rp : 0<r):((r^(3/2:ℝ):ℝ):ℂ)^2=(r:ℂ)^3 :=by
  have h:(r^(3/2:ℝ))^2=r^3:=by
    rw [←Real.rpow_natCast (r^(3/2:ℝ)) 2,←Real.rpow_mul rp.le]
    norm_num
  exact_mod_cast h

theorem det_limit {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℝ→Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (q : Tendsto P atTop (𝓝 B)) : Tendsto (fun r=>(P r).det) atTop (𝓝 B.det) :=by
  have h:Continuous (Matrix.det : Matrix ι ι ℂ→ℂ):=continuous_id.matrix_det
  exact h.continuousAt.tendsto.comp q

theorem physical_boundary_matrix_nonsingular {a g γ lam : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p)
    {v : Fin 5→ℂ→Cell} {z : ℂ} (j : ∀k,AnalyticAt ℂ (v k) z)
    (indep : (Matrix.of (fun i k=>v k z i):Five).det≠0) :
    (Matrix.of (fun i k=>observations (H.seedChannels γ lam (v k)) z i):Five).det≠0 :=by
  let Y:=frames H.chart γ lam z (fun k=>v k z)
  let P:=fun r : ℝ=>cutMatrix (Y r) r (r^(3/2:ℝ):ℝ) z (Real.log r)
  let B:Five:=fun i k=>observations (H.seedChannels γ lam (v k)) z i
  have q:Tendsto P atTop (𝓝 B):=by
    apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro k
    apply (tendsto_pi_nhds.mp (real_cut_limits H D F (j k)) i).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r er
    exact (cut_column (Y r) (Complex.ofReal_ne_zero.mpr er.ne') _ _ _ i k).symm
  obtain ⟨K,n,vol⟩:=nonzero_five_wave_volume H F γ lam z indep
  have w:Tendsto (fun r=>(P r).det) atTop (𝓝 K):=by
    apply vol.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r er
    exact (cut_determinant (Y r) (Complex.ofReal_ne_zero.mpr er.ne') (scalar_weight_square er) z (Real.log r)).symm
  exact (tendsto_nhds_unique (det_limit q) w).trans_ne n

#print axioms real_cut_limits
#print axioms physical_boundary_matrix_nonsingular
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
