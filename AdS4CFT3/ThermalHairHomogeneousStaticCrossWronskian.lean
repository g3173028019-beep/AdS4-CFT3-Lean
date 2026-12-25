import AdS4CFT3.ThermalHairHomogeneousBFNormalLimit

/-!
# The genuine homogeneous static/growing cross-Wronskian

Instead of assuming the homogeneous Jost family analytically
extends across zero or that the static scalar source is nonzero,
compare the actual selected constrained static continuation to
the actual real growing ingoing wave. The real-part optical
Wronskian satisfies

    W=Re(psi_0)Re(eta_n)-Re(eta_0)Re(psi_n),
    W'=n² Re(psi_0)Re(psi_n)/S.

Its BF limit is Re(beta_0)Re(alpha_n)-Re(alpha_0)Re(beta_n),
including the full logarithmic normal remainder. Two true
Dirichlet or same real Robin source zeros imply zero UV cross
Wronskian even if the selected static determinant itself
vanishes. This is the correct comparison for a small-growth
gap without ignoring a possible static resonance.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def realStaticCrossWronskian (ψ₀ η₀ ψ η:ℝ→ℂ) (r:ℝ):ℝ:=
  (ψ₀ r).re*(η r).re-(η₀ r).re*(ψ r).re

theorem real_static_cross_Wronskian_jet {R n:ℝ} {s U:ℝ→ℝ}
    {ψ₀ η₀ ψ η:ℝ→ℂ}
    (S:RealOpticalMasterRows R 0 s U ψ₀ η₀)
    (H:RealOpticalMasterRows R (n:ℂ) s U ψ η)
    {r:ℝ} (hr:R<r) (sn:s r≠0):
    HasDerivAt (realStaticCrossWronskian ψ₀ η₀ ψ η)
      (n^2/s r*(ψ₀ r).re*(ψ r).re) r:=by
  have x0:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (S.field r hr)
  have y0:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (S.normal r hr)
  have x:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (H.field r hr)
  have y:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (H.normal r hr)
  apply ((x0.fun_mul y).fun_sub (y0.fun_mul x)).congr_deriv
  simp [Function.comp_apply,Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.div_re,
    Complex.div_im,Complex.add_re,Complex.add_im,Complex.normSq_apply,←Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im]
  field_simp [sn] <;> ring

theorem real_static_cross_Wronskian_BF_identity {r:ℝ} (rp:0<r)
    {s:ℝ→ℝ} (sn:s r≠0) (ψ₀ η₀ ψ η:ℝ→ℂ):
    realStaticCrossWronskian ψ₀ η₀ ψ η r=s r/r^2*(
      (homogeneousBFValue ψ₀ r).re*(homogeneousBFNormal s ψ η r).re-
      (homogeneousBFNormal s ψ₀ η₀ r).re*(homogeneousBFValue ψ r).re):=by
  unfold realStaticCrossWronskian homogeneousBFNormal
  simp [homogeneousBFValue,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
    Complex.normSq_apply,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
  field_simp [rp.ne',sn]
  rw [Real.sq_sqrt rp.le]
  ring

theorem physical_BF_log_subtracted_normal_limit {μ:ℝ} {s:ℝ→ℝ}
    {ψ η:ℝ→ℂ} {α β:ℂ} (F:HomogeneousBFTrace μ s ψ η α β):
    Tendsto (fun r=>homogeneousBFValue ψ r-dynBFLog μ r*homogeneousBFNormal s ψ η r)
      atTop (𝓝 β):=by
  apply (show Tendsto (fun r=>homogeneousBFValue ψ r-dynBFLog μ r*α-
    dynBFLog μ r*(homogeneousBFNormal s ψ η r-α)) atTop (𝓝 β)
    by simpa only [sub_zero] using F.response.sub F.normal).congr'
  filter_upwards with r
  ring

theorem actual_static_cross_Wronskian_BF_limit {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {ψ₀ η₀ ψ η:ℝ→ℂ} {α₀ β₀ α β:ℂ}
    (S:HomogeneousBFTrace P.mu P.s ψ₀ η₀ α₀ β₀)
    (H:HomogeneousBFTrace P.mu P.s ψ η α β):
    Tendsto (realStaticCrossWronskian ψ₀ η₀ ψ η) atTop (𝓝 (β₀.re*α.re-α₀.re*β.re)):=by
  let X₀:=homogeneousBFValue ψ₀
  let X:=homogeneousBFValue ψ
  let N₀:=homogeneousBFNormal P.s ψ₀ η₀
  let N:=homogeneousBFNormal P.s ψ η
  let L:=dynBFLog P.mu
  have sβ:=Complex.continuous_re.continuousAt.tendsto.comp (physical_BF_log_subtracted_normal_limit S)
  have hβ:=Complex.continuous_re.continuousAt.tendsto.comp (physical_BF_log_subtracted_normal_limit H)
  have sα:=Complex.continuous_re.continuousAt.tendsto.comp (actual_homogeneous_BF_normal_limit B.mupos S)
  have hα:=Complex.continuous_re.continuousAt.tendsto.comp (actual_homogeneous_BF_normal_limit B.mupos H)
  have m:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have M:=m.mul ((sβ.mul hα).sub (sα.mul hβ))
  rw [one_mul] at M
  apply M.congr'
  filter_upwards [eventually_gt_atTop P.R] with r hr
  change P.s r/r^2*((X₀ r-L r*N₀ r).re*(N r).re-(N₀ r).re*(X r-L r*N r).re)=_
  rw [real_static_cross_Wronskian_BF_identity (T.radius.trans hr) (T.speed r hr).ne']
  change P.s r/r^2*((X₀ r-L r*N₀ r).re*(N r).re-(N₀ r).re*(X r-L r*N r).re)=
    P.s r/r^2*((X₀ r).re*(N r).re-(N₀ r).re*(X r).re)
  unfold L dynBFLog
  simp [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring <;> simp

theorem static_cross_Wronskian_common_source_zero {α₀ β₀ α β:ℂ}
    (H:(α₀=0∧α=0)∨∃κ:ℝ,β₀=(κ:ℂ)*α₀∧β=(κ:ℂ)*α):
    β₀.re*α.re-α₀.re*β.re=0:=by
  rcases H with ⟨e,f⟩|⟨κ,e,f⟩
  · rw [e,f,Complex.zero_re]
    ring
  · rw [e,f]
    simp [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring

theorem actual_static_cross_Wronskian_tip_zero {R n:ℝ} (np:0<n)
    {s τ:ℝ→ℝ} {ψ₀ η₀ ψ η b₀ c₀ b c:ℝ→ℂ} {bH cH bH₀ cH₀:ℂ}
    (Z:HomogeneousAdvancedTrace R s τ 0 ψ₀ η₀ b₀ c₀ bH₀ cH₀)
    (A:HomogeneousAdvancedTrace R s τ (n:ℂ) ψ η b c bH cH)
    (st:Tendsto s (𝓝[>]R) (𝓝 0)) (opt:Tendsto τ (𝓝[>]R) atBot):
    Tendsto (realStaticCrossWronskian ψ₀ η₀ ψ η) (𝓝[>]R) (𝓝 0):=by
  have h:=actual_optical_factor_zero opt (show 0<(n:ℂ).re from np)
  have v:Tendsto ψ (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>Complex.exp ((n:ℂ)*(τ r:ℂ))*b r) (𝓝[>]R) (𝓝 0)
      by simpa only [zero_mul] using h.mul A.size).congr'
    exact A.field.mono (fun _ e=>e.symm)
  have s0:Tendsto (fun r=>(s r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp st
  have eta:Tendsto η (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>Complex.exp ((n:ℂ)*(τ r:ℂ))*((n:ℂ)*b r+(s r:ℂ)*c r))
      (𝓝[>]R) (𝓝 0) by simpa only [zero_mul] using h.mul ((A.size.const_mul (n:ℂ)).add (s0.mul A.gradient))).congr'
    exact A.normal.mono (fun _ e=>e.symm)
  have v0:Tendsto ψ₀ (𝓝[>]R) (𝓝 bH₀):=by
    apply Z.size.congr'
    filter_upwards [Z.field] with r e
    simpa only [zero_mul,Complex.exp_zero,one_mul] using e.symm
  have eta0:Tendsto η₀ (𝓝[>]R) (𝓝 0):=by
    apply (show Tendsto (fun r=>(s r:ℂ)*c₀ r) (𝓝[>]R) (𝓝 0)
      by simpa only [zero_mul] using s0.mul Z.gradient).congr'
    filter_upwards [Z.normal] with r e
    simpa only [zero_mul,Complex.exp_zero,zero_add,one_mul] using e.symm
  have x0:=Complex.continuous_re.continuousAt.tendsto.comp v0
  have x:=Complex.continuous_re.continuousAt.tendsto.comp v
  have y0:=Complex.continuous_re.continuousAt.tendsto.comp eta0
  have y:=Complex.continuous_re.continuousAt.tendsto.comp eta
  change Tendsto (fun r=>(ψ₀ r).re*(η r).re-(η₀ r).re*(ψ r).re) _ _
  simpa only [Function.comp_def,Complex.zero_re,mul_zero,zero_mul,sub_zero] using (x0.mul y).sub (y0.mul x)

#print axioms real_static_cross_Wronskian_jet
#print axioms actual_static_cross_Wronskian_BF_limit
#print axioms actual_static_cross_Wronskian_tip_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
