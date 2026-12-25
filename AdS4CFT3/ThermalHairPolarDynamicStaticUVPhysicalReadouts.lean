import AdS4CFT3.ThermalHairPolarSpectralBoundaryGerm
import AdS4CFT3.ThermalHairPolarSpectralStrongBF
import AdS4CFT3.ThermalHairPolarDynamicActualBFWeight
import AdS4CFT3.ThermalHairPolarDynamicRealHamiltonian
import AdS4CFT3.ThermalHairPolarDynamicUVBackgroundRates

/-!
# Genuine actual static-centered physical BF / metric source germ

The true polynomial Cauchy ray is holomorphic at z=0
when initialized by the normalized physical advanced
horizon germ. Its Jordan momentum is not confused with
the physical KG normal: the scalar polynomial velocity
converts the exact derivative, and the uniform BF error
estimates yield the actual strong raw normal readout.
Only the leading boundary metric source is needed for
the source determinant; no subleading Brown–York data
are imposed here.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real Complex FiniteTransfer UniformBoundary DynamicChart UVScale
open scoped Topology

theorem actual_power_error_tendsto {q:ℝ→ℂ} {L:ℂ} {k t:ℝ} (tp:0<t)
    (cap:∀ᶠ r:ℝ in atTop,‖q r-L‖≤k/r^t):Tendsto q atTop (𝓝 L):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) cap
  simpa [Function.comp_def,div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop tp)).const_mul k

theorem RealExterior.scalar_normal_from_physical_ray {a g:ℝ} {d s Z φ p:ℝ→ℝ}
    (H:RealExterior a d s Z φ p g) (γ l:ℝ) (v:ℂ→Cell) (z:ℂ)
    {r:ℝ} (ar:a<r):
    trueNormal (H.propagated γ l v) r z=
      fieldN dynBFWeight (realLift s) (H.chart.solution γ l z (v z)) r:=by
  let w:=H.chart.solution γ l z (v z)
  have rp:=H.chart.positive.trans ar
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  let x:Ici a:=⟨r,ar.le⟩
  obtain ⟨_,S,_,_,_,_⟩:=H.realRows x
  have sn:(s r:ℂ)≠0:=by rw [←S];exact H.chart.speedNZ x
  have J:HasDerivAt (fun t=>w t 3) (w r 4/((r:ℂ)^2*(s r:ℂ))) r:=by
    have h:=hasDerivAt_pi.mp ((H.chart.cauchy γ l z (v z)).2 r ar) 3
    dsimp only [RayGeometry.row,polynomialVelocity,pack] at h
    rw [S] at h
    exact h
  have E:(fun t=>(H.propagated γ l v z t) 3)=(fun t=>w t 3):=by funext t;rfl
  unfold trueNormal fieldN
  rw [E,J.deriv,dynBFWeight_rpow r rp.le]
  change ((r^(3/2:ℝ):ℝ):ℂ)*((3/2:ℂ)*w r 3+(r:ℂ)*(w r 4/((r:ℂ)^2*(s r:ℂ))))=_
  dsimp [realLift]
  field_simp [rn,sn] <;> ring

theorem RealExterior.actual_analytic_BF_and_metric_source {a g:ℝ} {d s Z φ p:ℝ→ℝ}
    (H:RealExterior a d s Z φ p g) (F:GeometricRates d s Z φ p)
    (γ l:ℝ) {v:ℂ→Cell} {z₀:ℂ} (A:AnalyticAt ℂ v z₀)
    {μ:ℝ} (mp:0<μ):
    let y:=H.propagated γ l v
    let m:=terminal (angularTrace y)
    let α:=terminal (slopeTrace y)
    let β:=scalePart μ y
    AnalyticAt ℂ m z₀∧AnalyticAt ℂ α z₀∧AnalyticAt ℂ β z₀∧
      (∀ᶠ z:ℂ in 𝓝 z₀,
        let w:=H.chart.solution γ l z (v z)
        Tendsto (fun r=>w r 2) atTop (𝓝 (m z)) ∧
        BFPacket (dynBFLog μ) dynBFWeight (realLift s) w (α z) (β z)):=by
  let y:=H.propagated γ l v
  let m:=terminal (angularTrace y)
  let α:=terminal (slopeTrace y)
  let β:=scalePart μ y
  obtain ⟨ε,ep,c,M,L,ac,W,finite⟩:=H.construct_window F γ l A
  have A₀:=H.true_boundary_germ F γ l A 0
  refine ⟨A₀.1,A₀.2.1,A₀.2.2.1.add (analyticAt_const.mul A₀.2.1),?_⟩
  filter_upwards [Metric.ball_mem_nhds z₀ ep] with z hz
  let w:=H.chart.solution γ l z (v z)
  have h0:Tendsto (fun r=>w r 0) atTop (𝓝 0):=by
    apply actual_power_error_tendsto (t:=3/4) (by norm_num)
    filter_upwards [eventually_ge_atTop c] with r cr
    rw [sub_zero]
    exact (W.uniform_decay hz cr).2 0 (by decide)
  have mY:Tendsto (fun r=>angularTrace y r z) atTop (𝓝 (m z)):=W.common_metric.has_limit hz
  have mW:Tendsto (fun r=>w r 2) atTop (𝓝 (m z)):=by
    apply (show Tendsto (fun r=>angularTrace y r z-w r 0/2) atTop (𝓝 (m z)) by
      simpa only [zero_div,sub_zero] using mY.sub (h0.div_const 2)).congr'
    filter_upwards with r
    dsimp [angularTrace,y,RealExterior.propagated,physicalState,jordan,canonScaled,pack,w]
    ring
  refine ⟨mW,?_⟩
  constructor
  · have val:Tendsto (fun r:ℝ=>((r^(3/2:ℝ):ℝ):ℂ)*y z r 3-(Real.log (r/μ):ℂ)*α z)
        atTop (𝓝 (β z)):=by
      apply actual_power_error_tendsto (t:=1/8) (by norm_num)
      exact (eventually_ge_atTop c).mono (fun r h=>W.uniform_physical_value hz h mp)
    apply val.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r rp
    rw [dynBFWeight_rpow r rp]
    rfl
  · have normal:Tendsto (fun r:ℝ=>(Real.log (r/μ):ℂ)*(trueNormal y r z-α z)) atTop (𝓝 0):=by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
        (g:=fun r:ℝ=>5*monitor c M L*(Real.log (r/μ)/r^(1/4:ℝ)))
      · filter_upwards [eventually_ge_atTop c,eventually_ge_atTop μ] with r hc hμ
        have pos:0≤Real.log (r/μ):=Real.log_nonneg ((one_le_div mp).mpr hμ)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
        exact (mul_le_mul_of_nonneg_left (W.true_normal_bound hz hc) pos).trans_eq (by ring)
      · simpa using (shifted_log_small_power mp (t:=1/4) (by norm_num)).const_mul (5*monitor c M L)
    apply normal.congr'
    filter_upwards [eventually_gt_atTop a] with r ar
    rw [H.scalar_normal_from_physical_ray γ l v z ar]
    rfl

#print axioms RealExterior.actual_analytic_BF_and_metric_source
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
