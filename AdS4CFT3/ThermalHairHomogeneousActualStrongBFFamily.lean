import AdS4CFT3.ThermalHairHomogeneousStrongBFSubtraction
import AdS4CFT3.ThermalHairHomogeneousCommonBFTransfer
import AdS4CFT3.ThermalHairHomogeneousActualJostConnection

/-!
# Actual homogeneous strong BF coefficients without a static reference input

For the genuine homogeneous optical equation the physical BF
logarithmic slope and finite value are the terminal values of
N and X-log(r/mu) N. The actual compactified coefficients give an
integrable common bound on their full two-row derivative system.
The common transfer proof constructs these endpoints and proves
the logarithmically weighted normal remainder tends to zero. For
the normalized actual Jost family the finite-radius holomorphy then
passes to the two true BF coefficients on Re z>0, independent of any
separate nonzero static Jacobi reference solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex MeasureTheory Polar.UniformBoundary
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def familyNormal (P:PhysicalWeylProblem) (ψ η:ℂ→ℝ→ℂ) (r:ℝ) (z:ℂ):ℂ:=
  homogeneousBFNormal P.s (ψ z) (η z) r

def familySubtraction (P:PhysicalWeylProblem) (ψ η:ℂ→ℝ→ℂ) (r:ℝ) (z:ℂ):ℂ:=
  homogeneousBFSubtracted P.mu P.s (ψ z) (η z) r

def familySlopeDerivative (P:PhysicalWeylProblem) (ψ η:ℂ→ℝ→ℂ) (r:ℝ) (z:ℂ):ℂ:=
  subtractedSlopeRow P z (fun t=>familySubtraction P ψ η t z) (fun t=>familyNormal P ψ η t z) r

def familyValueDerivative (P:PhysicalWeylProblem) (ψ η:ℂ→ℝ→ℂ) (r:ℝ) (z:ℂ):ℂ:=
  subtractedValueRow P z (fun t=>familySubtraction P ψ η t z) (fun t=>familyNormal P ψ η t z) r

def actualHomogeneousAlpha (P:PhysicalWeylProblem) (ψ η:ℂ→ℝ→ℂ):ℂ→ℂ:=
  terminal (familyNormal P ψ η)

def actualHomogeneousBeta (P:PhysicalWeylProblem) (ψ η:ℂ→ℝ→ℂ):ℂ→ℂ:=
  terminal (familySubtraction P ψ η)

theorem actual_homogeneous_BF_family_common_normals {P:PhysicalWeylProblem}
    (B:WeylBackground P) {ψ η:ℂ→ℝ→ℂ}
    {Ω:Set ℂ} {a C Z K:ℝ} (ap:max P.R 1<a) (Cp:0≤C) (Kp:0≤K)
    (bounded:∀z∈Ω,‖z‖≤Z)
    (H:∀z∈Ω,RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) (ψ z) (η z))
    (rowBound:∀r≥a,∀z:ℂ,‖z‖≤Z→∀Y Q:ℝ→ℂ,
      ‖subtractedValueRow P z Y Q r‖≤C/r^2*(‖Y r‖+‖Q r‖)∧
      ‖subtractedSlopeRow P z Y Q r‖≤C/r^2*(‖Y r‖+‖Q r‖))
    (base:∀z∈Ω,Complex.normSq (familySubtraction P ψ η a z)+
      Complex.normSq (familyNormal P ψ η a z)≤K):
    ∃H:ℝ,0≤H∧
      CommonNormal Ω a (familySubtraction P ψ η) (familyValueDerivative P ψ η) (fun r=>H/r^2)∧
      CommonNormal Ω a (familyNormal P ψ η) (familySlopeDerivative P ψ η) (fun r=>H/r^2):=by
  have a0:0<a:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
  have F(z:ℂ)(hz:z∈Ω)(r:ℝ)(hr:a≤r):
      HasDerivAt (fun t=>familySubtraction P ψ η t z) (familyValueDerivative P ψ η r z) r:=
    (actual_homogeneous_subtracted_BF_rows B (H z hz) (ar.trans_le hr)).1
  have N(z:ℂ)(hz:z∈Ω)(r:ℝ)(hr:a≤r):
      HasDerivAt (fun t=>familyNormal P ψ η t z) (familySlopeDerivative P ψ η r z) r:=
    (actual_homogeneous_subtracted_BF_rows B (H z hz) (ar.trans_le hr)).2
  have G(z:ℂ)(hz:z∈Ω)(r:ℝ)(hr:a≤r):
      ‖familyValueDerivative P ψ η r z‖≤C/r^2*(‖familySubtraction P ψ η r z‖+‖familyNormal P ψ η r z‖)∧
      ‖familySlopeDerivative P ψ η r z‖≤C/r^2*(‖familySubtraction P ψ η r z‖+‖familyNormal P ψ η r z‖):=
    rowBound r hr z (bounded z hz) _ _
  refine ⟨C*(K*Real.exp (4*C/a)+2),by positivity,?_⟩
  exact actual_two_trace_common_normal a0 Cp Kp F N G base

theorem actual_BF_trace_from_common_normals {P:PhysicalWeylProblem} (B:WeylBackground P)
    {ψ η:ℂ→ℝ→ℂ} {Ω:Set ℂ} {a H:ℝ} (ap:0<a) (Hp:0≤H)
    (F:CommonNormal Ω a (familySubtraction P ψ η) (familyValueDerivative P ψ η) (fun r=>H/r^2))
    (N:CommonNormal Ω a (familyNormal P ψ η) (familySlopeDerivative P ψ η) (fun r=>H/r^2))
    {z:ℂ} (hz:z∈Ω):
    HomogeneousBFTrace P.mu P.s (ψ z) (η z)
      (actualHomogeneousAlpha P ψ η z) (actualHomogeneousBeta P ψ η z):=by
  have A:=N.has_limit hz
  have D:=F.has_limit hz
  let α:=actualHomogeneousAlpha P ψ η z
  let β:=actualHomogeneousBeta P ψ η z
  have slopeErr:∀r≥a,‖familyNormal P ψ η r z-α‖≤H/r:=by
    intro r hr
    simpa only [norm_sub_rev,α,actualHomogeneousAlpha] using common_normal_inverse_square_error ap N hz hr
  have sq:Tendsto (fun r:ℝ=>(Real.sqrt r)⁻¹) atTop (𝓝 0):=
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp Real.tendsto_sqrt_atTop
  have margin:Tendsto (fun r=>dynBFLog P.mu r*(familyNormal P ψ η r z-α)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (by
      simpa only [mul_zero] using sq.const_mul H)
    filter_upwards [eventually_ge_atTop a,eventually_gt_atTop (0:ℝ),actual_BF_log_sqrt_bound B.mupos] with r hr rp log
    rw [norm_mul]
    calc
      _ ≤ Real.sqrt r*(H/r):=mul_le_mul log (slopeErr r hr) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = H*(Real.sqrt r)⁻¹:=by
        calc
          _ = H*Real.sqrt r/(Real.sqrt r)^2:=by rw [Real.sq_sqrt rp.le];ring
          _ = _ :=by field_simp [(Real.sqrt_pos.mpr rp).ne'] <;> ring
  refine ⟨?_,margin⟩
  apply (show Tendsto (fun r=>familySubtraction P ψ η r z+dynBFLog P.mu r*(familyNormal P ψ η r z-α)) atTop (𝓝 β)
    by simpa only [β,actualHomogeneousBeta,add_zero] using D.add margin).congr'
  filter_upwards with r
  unfold familySubtraction homogeneousBFSubtracted familyNormal α
  ring

theorem actual_homogeneous_strong_BF_family {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (ψ η:ℂ→ℝ→ℂ)
    (H:∀z:ℂ,0≤z.re→RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) (ψ z) (η z)):
    ∀z:ℂ,0≤z.re→HomogeneousBFTrace P.mu P.s (ψ z) (η z)
      (actualHomogeneousAlpha P ψ η z) (actualHomogeneousBeta P ψ η z):=by
  intro z zp
  obtain ⟨C,a,Cp,ap,row⟩:=actual_homogeneous_subtracted_row_uniform_bound B T ‖z‖ (norm_nonneg _)
  let Ω:Set ℂ:={z}
  let K:=Complex.normSq (familySubtraction P ψ η a z)+Complex.normSq (familyNormal P ψ η a z)
  have Kp:0≤K:=add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have normZ(w:ℂ)(hw:w∈Ω):‖w‖≤‖z‖:=by
    have e:w=z:=hw
    rw [e]
  have rows(w:ℂ)(hw:w∈Ω):RealOpticalMasterRows P.R w P.s (actualHomogeneousPotential P) (ψ w) (η w):=by
    have e:w=z:=hw
    rw [e]
    exact H z zp
  have base(w:ℂ)(hw:w∈Ω):Complex.normSq (familySubtraction P ψ η a w)+
      Complex.normSq (familyNormal P ψ η a w)≤K:=by
    have e:w=z:=hw
    rw [e]
  obtain ⟨H,Hp,F,N⟩:=actual_homogeneous_BF_family_common_normals B ap Cp Kp normZ rows row base
  exact actual_BF_trace_from_common_normals B (zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap))
    Hp F N (show z∈Ω from rfl)

theorem homogeneous_BF_normal_frequency_analytic {P:PhysicalWeylProblem}
    {ψ η:ℂ→ℝ→ℂ} {r:ℝ} {z:ℂ}
    (ha:AnalyticAt ℂ (fun w=>ψ w r) z) (hb:AnalyticAt ℂ (fun w=>η w r) z):
    AnalyticAt ℂ (familySubtraction P ψ η r) z∧AnalyticAt ℂ (familyNormal P ψ η r) z:=by
  have X:AnalyticAt ℂ (fun w=>homogeneousBFValue (ψ w) r) z:=analyticAt_const.mul ha
  have N:AnalyticAt ℂ (familyNormal P ψ η r) z:=
    (analyticAt_const.mul hb).add (X.div analyticAt_const (by norm_num))
  exact ⟨X.sub (analyticAt_const.mul N),N⟩

theorem actual_homogeneous_BF_coefficients_analytic {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (ψ η:ℂ→ℝ→ℂ)
    (H:∀z:ℂ,0≤z.re→RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) (ψ z) (η z))
    (ana:∀r>P.R,∀z:ℂ,0<z.re→AnalyticAt ℂ (fun w=>ψ w r) z∧AnalyticAt ℂ (fun w=>η w r) z)
    {z₀:ℂ} (zp:0<z₀.re):
    AnalyticAt ℂ (actualHomogeneousAlpha P ψ η) z₀∧
      AnalyticAt ℂ (actualHomogeneousBeta P ψ η) z₀:=by
  let Z:=‖z₀‖+1
  have Zp:0≤Z:=by dsimp [Z];positivity
  obtain ⟨C,a,Cp,ap,row⟩:=actual_homogeneous_subtracted_row_uniform_bound B T Z Zp
  have ar:P.R<a:=(le_max_left P.R 1).trans_lt ap
  let base:=fun z:ℂ=>Complex.normSq (familySubtraction P ψ η a z)+Complex.normSq (familyNormal P ψ η a z)
  let K:=base z₀+1
  have Kp:0≤K:=by
    dsimp [K,base]
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) zero_le_one
  have data:=homogeneous_BF_normal_frequency_analytic (P:=P) (ana a ar z₀ zp).1 (ana a ar z₀ zp).2
  have cont:ContinuousAt base z₀:=
    (Complex.continuous_normSq.continuousAt.comp data.1.continuousAt).add
      (Complex.continuous_normSq.continuousAt.comp data.2.continuousAt)
  have Cb:∀ᶠ z in 𝓝 z₀,base z<K:=cont.eventually (Iio_mem_nhds (lt_add_one _))
  have re:∀ᶠ z:ℂ in 𝓝 z₀,0<z.re:=Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds zp)
  have norm:∀ᶠ z:ℂ in 𝓝 z₀,‖z‖<Z:=continuous_norm.continuousAt.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨ε,ep,E⟩:=Metric.mem_nhds_iff.mp ((re.and norm).and Cb)
  let Ω:=Metric.ball z₀ ε
  have nz(z:ℂ)(hz:z∈Ω):0<z.re:=(E hz).1.1
  obtain ⟨M,Mp,F,N⟩:=actual_homogeneous_BF_family_common_normals B ap Cp Kp
    (Ω:=Ω) (fun z hz=>(E hz).1.2.le) (fun z hz=>H z (nz z hz).le)
    row (fun z hz=>(E hz).2.le)
  have DA:∀ᶠ r in atTop,DifferentiableOn ℂ (familyNormal P ψ η r) Ω:=by
    filter_upwards [eventually_gt_atTop P.R] with r hr
    intro z hz
    exact (homogeneous_BF_normal_frequency_analytic (P:=P) (ana r hr z (nz z hz)).1
      (ana r hr z (nz z hz)).2).2.differentiableAt.differentiableWithinAt
  have DB:∀ᶠ r in atTop,DifferentiableOn ℂ (familySubtraction P ψ η r) Ω:=by
    filter_upwards [eventually_gt_atTop P.R] with r hr
    intro z hz
    exact (homogeneous_BF_normal_frequency_analytic (P:=P) (ana r hr z (nz z hz)).1
      (ana r hr z (nz z hz)).2).1.differentiableAt.differentiableWithinAt
  exact ⟨(N.spectral_limit Metric.isOpen_ball DA).1.analyticAt (Metric.ball_mem_nhds z₀ ep),
    (F.spectral_limit Metric.isOpen_ball DB).1.analyticAt (Metric.ball_mem_nhds z₀ ep)⟩

theorem actual_homogeneous_normalized_strong_BF_family {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r):
    ∃(ψ η b c:ℂ→ℝ→ℂ)(cH:ℂ→ℂ)(α β:ℂ→ℂ),
      (∀z:ℂ,0≤z.re→
        OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) (ψ z) (η z)∧
        HomogeneousAdvancedTrace P.R P.s τ z (ψ z) (η z) (b z) (c z) P.R (cH z)∧
        HomogeneousBFTrace P.mu P.s (ψ z) (η z) (α z) (β z))∧
      (∀z:ℂ,0<z.re→AnalyticAt ℂ α z∧AnalyticAt ℂ β z):=by
  obtain ⟨ψ,η,b,c,cH,W,ana⟩:=actual_homogeneous_normalized_ingoing_exists P B T clock
  have H(z:ℂ)(hz:0≤z.re):RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) (ψ z) (η z):=
    actual_homogeneous_real_optical_rows B (W z hz).1
  refine ⟨ψ,η,b,c,cH,actualHomogeneousAlpha P ψ η,actualHomogeneousBeta P ψ η,?_,?_⟩
  · intro z hz
    exact ⟨(W z hz).1,(W z hz).2,actual_homogeneous_strong_BF_family B T ψ η H z hz⟩
  · intro z hz
    exact actual_homogeneous_BF_coefficients_analytic B T ψ η H ana hz

#print axioms actual_homogeneous_strong_BF_family
#print axioms actual_homogeneous_BF_coefficients_analytic
#print axioms actual_homogeneous_normalized_strong_BF_family
end AdS4CFT3.Scalar.Thermal.Homogeneous
