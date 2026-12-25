import AdS4CFT3.ThermalBFRingdown
import AdS4CFT3.ThermalPacketPhysical
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Distributed (generally nonseparable) finite-band pulses and the genuine
hyperbolic spectral weight. Time-moment bounds and Borel measurability are
derived from the source; no transform-domain dynamics are assumed. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate FourierTransform
noncomputable section

structure BFHistoryBand (F:ℝ→ℝ→ℂ)(b C:ℝ):Prop where
  joint : Measurable (fun p:ℝ×ℝ=>F p.1 p.2)
  bound_pos : 0≤C
  fibre : ∀k∈Ioo (0:ℝ) b,IntegrableOn (F k) (Ici 0)
  bound : ∀k∈Ioo (0:ℝ) b,bfHistoryMass (F k)≤C

def bfUnit (x:ℝ):ℂ:=Complex.exp (I*(x:ℂ))
lemma bfUnit_meas : Measurable bfUnit:=by unfold bfUnit;fun_prop
lemma bfUnit_norm (x:ℝ):‖bfUnit x‖=1:=bfPhase_norm x
lemma bfUnit_negconj (x:ℝ):conj (bfUnit (-x))=bfUnit x:=by
  unfold bfUnit;rw[←Complex.exp_conj];simp
lemma bfUnit_add (x y:ℝ):bfUnit (x+y)=bfUnit x*bfUnit y:=by unfold bfUnit;push_cast;rw[mul_add,Complex.exp_add]
lemma bfPair_sq (x:ℝ)(a b:ℂ):‖bfUnit x*a+bfUnit (-x)*b‖^2=‖a‖^2+‖b‖^2+2*(bfUnit (2*x)*(a*conj b)).re:=by
  rw[←Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,norm_mul,bfUnit_norm,bfUnit_norm,one_mul,one_mul,map_mul,bfUnit_negconj,two_mul x,bfUnit_add]
  congr 3 <;> ring
lemma bfMass_meas {F:ℝ→ℝ→ℂ}(H:Measurable (fun p:ℝ×ℝ=>F p.1 p.2)):Measurable (fun k=>bfHistoryMass (F k)):=H.norm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ici 0)) |>.measurable
lemma bfMoment_meas {F:ℝ→ℝ→ℂ}(H:Measurable (fun p:ℝ×ℝ=>F p.1 p.2))(n:ℕ){q:ℝ→ℝ}(Q:Measurable q):
    Measurable (fun k:ℝ=>bfHistoryMode n (q k) (F k)):=by
  have A:Measurable (fun p:ℝ×ℝ=>Complex.exp (bfRate n (q p.1)*(p.2:ℂ))*F p.1 p.2):=by
    apply Measurable.mul _ H;unfold bfRate;fun_prop
  exact A.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ici 0)) |>.measurable
lemma bfAfter_meas {F:ℝ→ℝ→ℂ}(H:Measurable (fun p:ℝ×ℝ=>F p.1 p.2))(t:ℝ):
    Measurable (fun k:ℝ=>bfAfter k (F k) t):=by
  have A:Measurable (fun p:ℝ×ℝ=>(bfImpulse p.1 (t+p.2):ℂ)*F p.1 p.2):=by
    apply Measurable.mul _ H;unfold bfImpulse;fun_prop
  exact A.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ici 0)) |>.measurable
lemma bfLead_band_meas {F:ℝ→ℝ→ℂ}(H:Measurable (fun p:ℝ×ℝ=>F p.1 p.2))(t:ℝ):
    Measurable (fun k:ℝ=>bfLead k (F k) t):=by
  have A:=bfMoment_meas H 0 (q:=id) measurable_id
  have B:=bfMoment_meas H 0 (q:=fun k:ℝ=>-k) measurable_id.neg
  unfold bfLead;apply Measurable.add <;> apply Measurable.mul
  · fun_prop
  · exact A
  · fun_prop
  · exact B
lemma bf_band_int {E:Type*}[NormedAddCommGroup E]{b:ℝ}{f:ℝ→E}(M:AEStronglyMeasurable f (volume.restrict (Ioo 0 b)))(C:ℝ)(B:∀k∈Ioo (0:ℝ) b,‖f k‖≤C):IntegrableOn f (Ioo 0 b):=by
  apply (integrableOn_const (C:=C) (by simp [Real.volume_Ioo])).mono' M
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=b))] with k K using B k K
lemma bfAfter_norm {F:ℝ→ℂ}(H:IntegrableOn F (Ici 0))(k:ℝ){t:ℝ}(T:0<t):‖bfAfter k F t‖≤1/Real.sinh t*bfHistoryMass F:=by simpa using driven_ringdown_error H 0 k T
lemma bf_fourier_escape (g:ℝ→ℂ):
    Tendsto (fun t:ℝ=>∫k:ℝ,bfUnit (2*k*t)*g k) atTop (𝓝 0):=by
  have T:Tendsto (fun t:ℝ=> -(t/Real.pi)) atTop (cocompact ℝ):=(tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const Real.pi_pos)).mono_right atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp T).congr' ?_
  filter_upwards with t;apply integral_congr_ae;filter_upwards with k
  simp only[Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,bfUnit]
  congr 2;push_cast;field_simp [Real.pi_ne_zero] <;> ring
#print axioms bf_fourier_escape
end
end AdS4CFT3.Scalar.Thermal
