import AdS4CFT3.ScalarMinkowskiFourier
import AdS4CFT3.ScalarRobinTimeSupport
import AdS4CFT3.ScalarLorentzFrame
import Mathlib.Analysis.Distribution.Support

/-! Distributional spacetime locality for the full unbounded continuum of
mixed scalar masses in 2+1 boundary dimensions: the retarded boundary
response has support inside the CLOSED forward light cone. This is not
just time causality at a fixed spatial momentum or a positive spectrum. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter FourierTransform
open scoped Topology SchwartzMap ENNReal
noncomputable section

def physical (k:Momentum):Momentum:=(2*π:ℝ) • k
private theorem physical_meas:Measurable physical:=by unfold physical;fun_prop
private theorem shifted_meas (s f c ε:ℝ):Measurable (shiftedResponse s f c ε):=by
  unfold shiftedResponse lorentzResponse response invariant;fun_prop
theorem boundary_meas {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):Measurable (boundaryResponse s f c):=by
  exact measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ)) (shifted_meas s f c)
    (tendsto_pi_nhds.mpr (fun k=>limiting_absorption hs ht hf hc k))

theorem boundR {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(k:Momentum):
    ‖boundaryResponse s f c k‖≤1/clearance s f:= by
  apply le_of_tendsto (limiting_absorption hs ht hf hc k).norm
  exact Eventually.of_forall (fun ε=>principal_response_bound hs ht hf hc (invariant (‖k.2‖^2) ((k.1:ℂ)+(ε:ℂ)*Complex.I)))

private theorem memLp_boundary {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):
    MemLp (fun k:Momentum=>boundaryResponse s f c (physical k)) ⊤ volume :=
  memLp_top_of_bound ((boundary_meas hs ht hf hc).comp physical_meas).aestronglyMeasurable _ (Eventually.of_forall fun k=>boundR hs ht hf hc _)

local instance momHaar'' : (volume (α:=Momentum)).IsAddHaarMeasure := by
  change ((volume (α:=ℝ)).prod (volume (α:=Plane))).IsAddHaarMeasure
  infer_instance

/-- Position-space retarded response as a native tempered distribution.
The (2π) scaling is fixed by mathlib's cycles-per-unit Fourier transform. -/
def retardedPosition {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):𝓢'(Momentum,ℂ):=
  PointwiseConvergenceCLM.precomp ℂ minkFourierCLM <|
    Lp.toTemperedDistribution ((memLp_boundary hs ht hf hc).toLp (fun k=>boundaryResponse s f c (physical k)))

theorem retardedPosition_apply {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(φ:𝓢(Momentum,ℂ)):
    retardedPosition hs ht hf hc φ=∫k:Momentum,minkFourierCLM φ k*boundaryResponse s f c (physical k) := by
  change Lp.toTemperedDistribution ((memLp_boundary hs ht hf hc).toLp (fun k:Momentum=>boundaryResponse s f c (physical k))) (minkFourierCLM φ)=_
  rw[Lp.toTemperedDistribution_apply];apply integral_congr_ae
  filter_upwards [(memLp_boundary hs ht hf hc).coeFn_toLp] with k hk;rw[hk];rfl

theorem retarded_covariance {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)
    (L:Momentum≃L[ℝ]Momentum)(hL:∀k,massSquared (L k)=massSquared k)(hT:0<(L rest).1)(φ:𝓢(Momentum,ℂ)):
    retardedPosition hs ht hf hc (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L φ)=retardedPosition hs ht hf hc φ := by
  rw[retardedPosition_apply,retardedPosition_apply]
  have H:=(lorentz_volume L hL).integral_comp L.toHomeomorph.measurableEmbedding (fun k:Momentum=>minkFourierCLM φ k*boundaryResponse s f c (physical k))
  apply Eq.trans _ H;apply integral_congr_ae;filter_upwards with k
  change _=minkFourierCLM φ (L k)*boundaryResponse s f c (physical (L k))
  rw[minkFourier_covariance L hL,show physical (L k)=L (physical k) by unfold physical;rw[map_smul],invariant_boundary L hL hT]

private theorem shifted_joint_zero {s f c ε:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hε:0<ε)
    {φ:𝓢(Momentum,ℂ)}(hφ:∀(t:ℝ)(x:Plane),0<t→φ (t,x)=0):
    (∫k:Momentum,minkFourierCLM φ k*shiftedResponse s f c ε (physical k))=0 := by
  let G:=minkFourierCLM φ
  obtain ⟨hG,hM⟩:=spectral_trace_integrable φ
  have hI:Integrable (fun k:Momentum=>G k*shiftedResponse s f c ε (physical k)) := by
    apply (hG.norm.mul_const (1/clearance s f)).mono' (G.continuous.measurable.mul ((shifted_meas _ _ _ _).comp physical_meas)).aestronglyMeasurable
    apply Eventually.of_forall;intro k;change ‖G k*shiftedResponse s f c ε (physical k)‖≤_
    rw[norm_mul];exact mul_le_mul_of_nonneg_left (principal_response_bound hs ht hf hc _) (norm_nonneg _)
  change (∫k:Momentum,G k*shiftedResponse s f c ε (physical k) ∂volume.prod volume)=_
  rw[integral_prod_symm _ hI];apply integral_eq_zero_of_ae
  filter_upwards [hG.prod_left_ae,hM.prod_left_ae] with p hp hmp
  change (∫ξ:ℝ,G (ξ,p)*shiftSlice s f c (‖(2*π:ℝ) • p‖^2) ε ξ)=0
  exact shifted_time_support hs ht hf hc (sq_nonneg _) hε hp hmp (fun τ hτ=>inverse_time_slice hφ p hp hτ)

theorem retarded_negative_time {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)
    {φ:𝓢(Momentum,ℂ)}(hφ:∀(t:ℝ)(x:Plane),0<t→φ (t,x)=0):
    retardedPosition hs ht hf hc φ=0 := by
  let G:=minkFourierCLM φ
  have H:Tendsto (fun ε=>∫k:Momentum,G k*shiftedResponse s f c ε (physical k)) (𝓝[>]0) (𝓝 (retardedPosition hs ht hf hc φ)) := by
    rw[retardedPosition_apply]
    apply tendsto_integral_filter_of_dominated_convergence (fun k:Momentum=>‖G k‖*(1/clearance s f))
    · exact Eventually.of_forall fun ε=>(G.continuous.measurable.mul ((shifted_meas _ _ _ ε).comp physical_meas)).aestronglyMeasurable
    · apply Eventually.of_forall;intro ε;apply Eventually.of_forall;intro k;rw[norm_mul]
      exact mul_le_mul_of_nonneg_left (principal_response_bound hs ht hf hc _) (norm_nonneg _)
    · exact G.integrable.norm.mul_const _
    · exact Eventually.of_forall fun k=>tendsto_const_nhds.mul (limiting_absorption hs ht hf hc (physical k))
  apply tendsto_nhds_unique H
  apply tendsto_const_nhds.congr';filter_upwards [self_mem_nhdsWithin] with ε he
  exact (shifted_joint_zero hs ht hf hc he hφ).symm

/-- In every inertial frame the retarded response vanishes on negative-time
tests. The spatial bound and null-front convention are encoded precisely by
mathlib's distributional support, with no assumption of massive microcausality. -/
theorem retarded_light_cone {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):
    Distribution.dsupport (retardedPosition hs ht hf hc)⊆closedFuture := by
  intro x hx;by_contra hn
  obtain ⟨L,hL,hT,hxL⟩:=separating_observer hn
  let O:Set Momentum:={y|(L y).1<0}
  have hOpen:IsOpen O:=isOpen_lt (continuous_fst.comp L.continuous) continuous_const
  have hVan:Distribution.IsVanishingOn (retardedPosition hs ht hf hc) O:=by
    intro φ hφ;let g:=SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm φ
    have h0(t:ℝ)(p:Plane)(ht':0<t):g (t,p)=0:=by
      change φ (L.symm (t,p))=0;by_contra h
      have hm:L.symm (t,p)∈tsupport φ:=subset_closure (show L.symm (t,p)∈Function.support φ from h)
      have hh:=hφ hm;change (L (L.symm (t,p))).1<0 at hh;rw[L.apply_symm_apply] at hh;exact (lt_asymm ht' hh)
    have hrec:SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L g=φ:=by ext y;change φ (L.symm (L y))=φ y;rw[L.symm_apply_apply]
    rw[←hrec,retarded_covariance hs ht hf hc L hL hT,retarded_negative_time hs ht hf hc h0]
  exact (Distribution.notMem_dsupport_iff x).mpr ⟨O,hVan,hOpen,hxL⟩ hx

#print axioms retarded_light_cone
end
end AdS4CFT3.Scalar.RobinSpectral
