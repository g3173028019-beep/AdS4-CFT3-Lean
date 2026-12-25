import AdS4CFT3.ScalarAlternateFlux

/-! The weighted extension functional is the physical scalar quadratic
action up to an explicit endpoint counterterm. Its continuum Fourier-slab
integral converges on the natural weighted L² domain. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def physicalScalarLift (s:ℝ)(u:ℝ→ℝ)(z:ℝ):=z^(3/2-s)*u z
def bareModeDensity (s w:ℝ)(φ:ℝ→ℝ)(z:ℝ):=
  (((deriv φ z)^2+4*w*(φ z)^2)/z^2+(s^2-9/4)*(φ z)^2/z^4)/2
def localActionEndpoint (s:ℝ)(u:ℝ→ℝ)(z:ℝ):=(3/2-s)/2*(z^(-2*s)*(u z)^2)
private def endpointSlope (s:ℝ)(u:ℝ→ℝ)(z:ℝ):=(3/2-s)/2*((-2*s)*z^(-2*s-1)*(u z)^2+z^(-2*s)*(2*u z*deriv u z))

private theorem endpoint_derivative {s z:ℝ}{u:ℝ→ℝ}(hz:0<z)(hu:DifferentiableAt ℝ u z):
    HasDerivAt (localActionEndpoint s u) (endpointSlope s u z) z := by
  apply (((hasDerivAt_rpow_const (p:= -2*s) (Or.inl hz.ne')).mul (hu.hasDerivAt.pow 2)).const_mul ((3/2-s)/2)).congr_deriv
  unfold endpointSlope;norm_num

/-- Pointwise off-shell counterterm identity for an arbitrary differentiable profile. -/
theorem bareModeDensity_split {s w z:ℝ}{u:ℝ→ℝ}(hz:0<z)(hu:DifferentiableAt ℝ u z):
    bareModeDensity s w (physicalScalarLift s u) z =
      weightedDirichletDensity s w u z+deriv (localActionEndpoint s u) z := by
  let t:=3/2-s
  have hl:HasDerivAt (physicalScalarLift s u) (z^t*(t/z*u z+deriv u z)) z := by
    apply ((hasDerivAt_rpow_const (p:=t) (Or.inl hz.ne')).mul hu.hasDerivAt).congr_deriv;rw [rpow_sub hz t 1,rpow_one];ring
  have he:(z^t)^2=z^3*z^(-2*s) := by rw [←rpow_natCast (z^t) 2,←rpow_mul hz.le,←rpow_natCast z 3,←rpow_add hz];dsimp[t];congr 1;ring
  have hz1:z^(1-2*s)=z*z^(-2*s) := by rw [show 1-2*s=1+(-2*s) by ring,rpow_add hz,rpow_one]
  rw [bareModeDensity,hl.deriv,(endpoint_derivative hz hu).deriv,weightedDirichletDensity,endpointSlope,physicalScalarLift]
  change (((z^t*(t/z*u z+deriv u z))^2+4*w*(z^t*u z)^2)/z^2+(s^2-9/4)*(z^t*u z)^2/z^4)/2=_
  rw [mul_pow,mul_pow,he,hz1,rpow_sub hz (-2*s) 1,rpow_one]
  dsimp[t];field_simp[hz.ne'];ring

/-- Physical free scalar action on the slab equals the weighted bulk energy
plus precisely the endpoint counterterm, before any cutoff is removed. -/
theorem bare_slab_identity {s w lo hi:ℝ}(hl:0<lo)(hh:0<hi)(u:ℝ→ℝ)
    (hu:∀t∈Set.uIcc lo hi,DifferentiableAt ℝ u t)(hdu:ContinuousOn (deriv u) (Set.uIcc lo hi)):
    (∫z in lo..hi,bareModeDensity s w (physicalScalarLift s u) z)=
    (∫z in lo..hi,weightedDirichletDensity s w u z)+localActionEndpoint s u hi-localActionEndpoint s u lo := by
  let S:=Set.uIcc lo hi
  have hp(t:ℝ)(ht:t∈S):0<t:=lt_of_lt_of_le (lt_min hl hh) ht.1
  have hU:ContinuousOn u S:=fun t ht=>(hu t ht).continuousAt.continuousWithinAt
  have hP(ex:ℝ):ContinuousOn (fun z:ℝ=>z^ex) S := fun t ht=>(continuousAt_rpow_const t ex (Or.inl (hp t ht).ne')).continuousWithinAt
  have hW:ContinuousOn (weightedDirichletDensity s w u) S := (((hP _).mul ((hdu.pow 2).add (continuousOn_const.mul (hU.pow 2)))).div_const 2)
  have hC:ContinuousOn (endpointSlope s u) S := continuousOn_const.mul
    (((continuousOn_const.mul (hP _)).mul (hU.pow 2)).add ((hP _).mul ((continuousOn_const.mul hU).mul hdu)))
  have he:(∫z in lo..hi,bareModeDensity s w (physicalScalarLift s u) z)=∫z in lo..hi,(weightedDirichletDensity s w u z+endpointSlope s u z) := by
    apply intervalIntegral.integral_congr;intro t ht;rw [bareModeDensity_split (hp t ht) (hu t ht),(endpoint_derivative (hp t ht) (hu t ht)).deriv]
  rw [he,intervalIntegral.integral_add hW.intervalIntegrable hC.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>endpoint_derivative (hp t ht) (hu t ht)) hC.intervalIntegrable];ring

/-- The rescaled bulk mode used by the action is exactly the position-kernel
convolution with a cosine source, not an independently declared solution. -/
theorem physicalLift_sourced {s z:ℝ}(hs:0<s)(hz:0<z)(ξ:E3):
    physicalScalarLift s (altProfile s (physicalFrequencySq ξ)) z=sourcedField (3/2+s) (cosineSource ξ) 0 z := by
  unfold physicalScalarLift altProfile;rw[←finite_mode_profile hs hz ξ,←mul_assoc,←rpow_add hz,show 3/2-s+(3/2+s-3)=0 by ring,rpow_zero,one_mul]

def spectralWeight (s:ℝ)(ξ:E3):=dtnWeight s (physicalFrequencySq ξ)
@[fun_prop] theorem spectralWeight_meas (s:ℝ):Measurable (spectralWeight s) := by unfold spectralWeight dtnWeight;fun_prop
theorem spectralWeight_nonneg {s:ℝ}(hs:0<s)(hs':s<1)(ξ:E3):0≤spectralWeight s ξ :=
  mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Gamma_pos_of_pos (by linarith)).le (Gamma_pos_of_pos hs).le)) (rpow_nonneg (frequency_nonneg _) _)
theorem spectralWeight_ae_pos {s:ℝ}(hs:0<s)(hs':s<1):∀ᵐξ:E3,0<spectralWeight s ξ :=
  (volume.ae_ne (0:E3)).mono (fun _ hξ=>dtnWeight_pos hs hs' (frequency_pos hξ))

def DirichletFormDomain (s:ℝ)(J:E3→ℝ):=Integrable (fun ξ:E3=>spectralWeight s ξ*(J ξ)^2)
def DirichletFormAction (s:ℝ)(J:E3→ℝ):=(∫ξ:E3,spectralWeight s ξ*(J ξ)^2)/2
def FourierSlabAction (s:ℝ)(J:E3→ℝ)(lo hi:ℝ):= ∫ξ:E3,(J ξ)^2*weightedModeAction s (physicalFrequencySq ξ) lo hi

/-- The boundary quadratic functional is derived from independent UV/IR
limits of the continuum on-shell bulk integral on its natural weighted L²
domain. This requires neither a finite number of modes nor J∈L¹. -/
theorem continuum_onShell_action {s:ℝ}(hs:0<s)(hs':s<1){J:E3→ℝ}(hJ:Measurable J)(hw:DirichletFormDomain s J):
    Tendsto (fun p:ℝ×ℝ=>FourierSlabAction s J p.1 p.2) ((𝓝[>]0) ×ˢ atTop) (𝓝 (DirichletFormAction s J)) := by
  let A:=fun ξ:E3=>spectralWeight s ξ*(J ξ)^2/2
  let U:=fun (t:ℝ)(ξ:E3)=>altProfile s (physicalFrequencySq ξ) t*altProfile (1-s) (physicalFrequencySq ξ) t
  let F:=fun (p:ℝ×ℝ)(ξ:E3)=> A ξ*(U p.1 ξ-U p.2 ξ)
  have hA:Measurable A:=by unfold A;fun_prop
  have hU (t:ℝ):Measurable (U t):= ((modeProfile_measurable s).comp (show Measurable (fun ξ:E3=>physicalFrequencySq ξ*t^2) by fun_prop)).mul
    ((modeProfile_measurable (1-s)).comp (show Measurable (fun ξ:E3=>physicalFrequencySq ξ*t^2) by fun_prop))
  have hB (t:ℝ)(ξ:E3):U t ξ∈Icc (0:ℝ) 1 := by
    have h1:=modeProfile_mem_unit hs (mul_nonneg (frequency_nonneg ξ) (sq_nonneg t))
    have h2:=modeProfile_mem_unit (show 0<1-s by linarith) (mul_nonneg (frequency_nonneg ξ) (sq_nonneg t))
    exact ⟨mul_nonneg h1.1 h2.1,(mul_le_mul_of_nonneg_right h1.2 h2.1).trans (by simpa using h2.2)⟩
  have hdc:=tendsto_integral_filter_of_dominated_convergence (l:=(𝓝[>] (0:ℝ)) ×ˢ atTop) (F:=F) (f:=A) A
    (Eventually.of_forall (fun p=>(hA.mul ((hU p.1).sub (hU p.2))).aestronglyMeasurable)) (Eventually.of_forall (fun p=>Eventually.of_forall (fun ξ=>by
      have hp:0≤A ξ:=div_nonneg (mul_nonneg (spectralWeight_nonneg hs hs' _) (sq_nonneg _)) (by norm_num)
      change |A ξ*(U p.1 ξ-U p.2 ξ)|≤A ξ
      rw[abs_mul,abs_of_nonneg hp];apply mul_le_of_le_one_right hp;rw[abs_le]
      constructor <;> linarith [(hB p.1 ξ).1,(hB p.1 ξ).2,(hB p.2 ξ).1,(hB p.2 ξ).2]))) (hw.div_const 2) (by
        filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
        have hp:=frequency_pos hξ;have ht:0<1-s:=by linarith
        have H:=(((altProfile_UV hs hp).mul (altProfile_UV ht hp)).comp tendsto_fst).sub (((altProfile_IR hs hp).mul (altProfile_IR ht hp)).comp tendsto_snd)
        have H':=H.const_mul (A ξ);simpa only [F,U,Function.comp_apply,mul_one,mul_zero,sub_zero] using H')
  have hval:(∫ξ:E3,A ξ)=DirichletFormAction s J := by unfold A DirichletFormAction;rw[integral_div]
  rw [hval] at hdc;apply hdc.congr'
  filter_upwards [prod_mem_prod self_mem_nhdsWithin (eventually_gt_atTop (0:ℝ))] with p hp
  apply integral_congr_ae;filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
  change A ξ*(U p.1 ξ-U p.2 ξ)=(J ξ)^2*weightedModeAction s (physicalFrequencySq ξ) p.1 p.2
  unfold A U spectralWeight
  rw [weightedModeAction_exact hs hs' (frequency_pos hξ) hp.1 hp.2];ring

#print axioms bare_slab_identity
#print axioms continuum_onShell_action
end
end AdS4CFT3.Scalar
