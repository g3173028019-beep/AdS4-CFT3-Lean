import AdS4CFT3.ScalarRobinRetarded
import AdS4CFT3.ScalarRobinBoundaryValue
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Fixed-frame retarded support for physical Fourier test pairs. The
real-axis and damped statements use the same multiplier with the true
iε time-energy shift. Fourier conventions: ξ cycles per unit time,
the physical angular energy is 2πξ. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory Set Filter FourierTransform
open scoped Topology SchwartzMap FourierTransform
noncomputable section

def angular (ξ:ℝ):ℝ:=2*π*ξ
def plusOsc (ξ τ:ℝ):ℂ:=Complex.exp ((angular ξ*τ:ℝ)*Complex.I)
def shiftSlice (s f c q ε ξ:ℝ):ℂ:=lorentzResponse s f c q ((angular ξ:ℂ)+(ε:ℂ)*Complex.I)
private theorem plus_norm (ξ τ:ℝ):‖plusOsc ξ τ‖=1:=by simp[plusOsc,Complex.norm_exp]
private theorem inv_fourier_integral (G:ℝ→ℂ)(τ:ℝ):(𝓕⁻ G) τ=∫ξ:ℝ,plusOsc ξ τ*G ξ:=by
  rw[Real.fourierInv_eq'];apply integral_congr_ae;filter_upwards with ξ
  simp only[smul_eq_mul,plusOsc,angular,RCLike.inner_apply,starRingEnd_apply,star_trivial]
  congr 2;push_cast;ring

private theorem moment_zero {G:ℝ→ℂ}(hG:Integrable G)(hM:Integrable (fun ξ:ℝ=>ξ • G ξ))
    (hz:∀τ:ℝ,0<τ→(𝓕⁻ G) τ=0){τ:ℝ}(hτ:0<τ):
    (𝓕⁻ (fun ξ:ℝ=>(-2*(π:ℂ)*Complex.I*(ξ:ℂ))*G ξ)) τ = 0 := by
  have he: (𝓕 G)=ᶠ[𝓝 (-τ)] (fun _=>0) := by
    filter_upwards [gt_mem_nhds (neg_neg_of_pos hτ)] with t ht
    have hh:=hz (-t) (neg_pos.mpr ht);rwa[Real.fourierInv_eq_fourier_neg,neg_neg] at hh
  have hd2:HasDerivAt (𝓕 G) 0 (-τ):=(hasDerivAt_const (-τ) (0:ℂ)).congr_of_eventuallyEq he
  have hd:=Real.hasDerivAt_fourier hG hM (-τ)
  rw[Real.fourierInv_eq_fourier_neg];exact hd.unique hd2

private theorem damp_shift {s f c q ε:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hε:0<ε)(ξ:ℝ):
    shiftSlice s f c q ε ξ=((ε:ℂ)-Complex.I*(angular ξ:ℂ))*
      ∫τ in Ioi (0:ℝ),plusOsc ξ τ*((exp (-ε*τ)*causalPrimitive s f c q τ:ℝ):ℂ) := by
  let w:ℂ:=(angular ξ:ℂ)+(ε:ℂ)*Complex.I
  have hw:0<w.im:=by simp[w,hε]
  have H:=retarded_transform (ω:=w) hs ht hf hc hq hw
  have he:-Complex.I*w=(ε:ℂ)-Complex.I*(angular ξ:ℂ):=by unfold w;ring_nf;rw[Complex.I_sq];ring
  rw[he] at H
  have hi:laplace (causalPrimitive s f c q) ((ε:ℂ)-Complex.I*(angular ξ:ℂ))=
      ∫τ in Ioi (0:ℝ),plusOsc ξ τ*((exp (-ε*τ)*causalPrimitive s f c q τ:ℝ):ℂ) := by
    unfold laplace;apply setIntegral_congr_fun measurableSet_Ioi;intro τ _
    dsimp only;unfold plusOsc;push_cast
    rw[←mul_assoc,←Complex.exp_add];congr 2;ring
  rw[hi] at H;exact H.symm

/-- A test whose inverse time Fourier transform has support in the nonpositive
half-line pairs to zero with the damped retarded response. Only the test's
L¹ norm and first frequency moment are used. -/
theorem shifted_time_support {s f c q ε:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hε:0<ε)
    {G:ℝ→ℂ}(hG:Integrable G)(hM:Integrable (fun ξ:ℝ=>ξ • G ξ))(hz:∀τ:ℝ,0<τ→(𝓕⁻ G) τ=0):
    (∫ξ:ℝ,G ξ*shiftSlice s f c q ε ξ)=0 := by
  let B:=fun ξ:ℝ=>(-2*(π:ℂ)*Complex.I*(ξ:ℂ))*G ξ
  let A:=fun ξ:ℝ=>(ε:ℂ)*G ξ+B ξ
  let Y:=fun τ:ℝ=>((exp (-ε*τ)*causalPrimitive s f c q τ:ℝ):ℂ)
  let F:=fun (ξ τ:ℝ)=>plusOsc ξ τ*(A ξ*Y τ)
  let μ:=volume.restrict (Ioi (0:ℝ))
  have hB:Integrable B:= (hM.const_mul (-2*(π:ℂ)*Complex.I)).congr (Eventually.of_forall (fun ξ=>by change (-2*(π:ℂ)*Complex.I)*(ξ • G ξ)=_;unfold B;rw[Complex.real_smul];ring))
  have hA:Integrable A:=(hG.const_mul (ε:ℂ)).add hB
  have hY:Integrable Y μ:=(causal_Laplace hs ht hf hc hq hε).1.ofReal
  have hAY:=hA.mul_prod hY
  have hFI:Integrable (Function.uncurry F) (volume.prod μ) := by
    apply hAY.norm.mono'
    · exact ((by unfold plusOsc angular;fun_prop:Measurable (fun z:ℝ×ℝ=>plusOsc z.1 z.2)).aestronglyMeasurable.mul hAY.aestronglyMeasurable)
    · apply Eventually.of_forall;intro z;change ‖plusOsc z.1 z.2*(A z.1*Y z.2)‖≤‖A z.1*Y z.2‖;rw[norm_mul,plus_norm,one_mul]
  have hAf(τ:ℝ)(ht':0<τ):(∫ξ:ℝ,plusOsc ξ τ*A ξ)=0 := by
    have hiG:Integrable (fun ξ=>plusOsc ξ τ*G ξ):=hG.norm.mono' ((by unfold plusOsc angular;fun_prop:Measurable (fun ξ=>plusOsc ξ τ)).aestronglyMeasurable.mul hG.aestronglyMeasurable) (Eventually.of_forall (fun ξ=>by rw[norm_mul,plus_norm,one_mul]))
    have hiB:Integrable (fun ξ=>plusOsc ξ τ*B ξ):=hB.norm.mono' ((by unfold plusOsc angular;fun_prop:Measurable (fun ξ=>plusOsc ξ τ)).aestronglyMeasurable.mul hB.aestronglyMeasurable) (Eventually.of_forall (fun ξ=>by rw[norm_mul,plus_norm,one_mul]))
    have he(ξ:ℝ):plusOsc ξ τ*A ξ=(ε:ℂ)*(plusOsc ξ τ*G ξ)+plusOsc ξ τ*B ξ:=by unfold A;ring
    simp_rw[he];rw[integral_add (hiG.const_mul _) hiB,integral_const_mul,←inv_fourier_integral G,←inv_fourier_integral B,hz τ ht',moment_zero hG hM hz ht',mul_zero,add_zero]
  calc
    _ = ∫ξ:ℝ,∫τ in Ioi (0:ℝ),F ξ τ := by
      apply integral_congr_ae;filter_upwards with ξ
      rw[damp_shift hs ht hf hc hq hε];have hx(τ:ℝ):F ξ τ=A ξ*(plusOsc ξ τ*Y τ):=by unfold F;ring
      simp_rw[hx,integral_const_mul];unfold A B angular Y;push_cast;ring
    _ = ∫τ in Ioi (0:ℝ),∫ξ:ℝ,F ξ τ := integral_integral_swap hFI
    _ = 0 := by
      apply integral_eq_zero_of_ae;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with τ ht'
      have he(ξ:ℝ):F ξ τ=(plusOsc ξ τ*A ξ)*Y τ:=by unfold F;ring
      change (∫ξ:ℝ,F ξ τ)=0;simp_rw[he,integral_mul_const,hAf τ ht',zero_mul]

#print axioms shifted_time_support
end
end AdS4CFT3.Scalar.RobinSpectral
