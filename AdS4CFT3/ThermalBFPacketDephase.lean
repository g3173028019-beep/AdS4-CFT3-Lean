import AdS4CFT3.ThermalBFPacketData

/-! The two counter-propagating QNM rays dephase for arbitrary independently
square-integrable spectral amplitudes, not merely smooth finite packets.
The cross term is identified as a genuine Fourier transform and vanishes by
Riemann–Lebesgue, with no distributional delta or random-phase assumption. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

def bfRays (A B:ℝ→ℂ)(t k:ℝ):ℂ:=bfUnit (k*t)*A k+bfUnit (-(k*t))*B k
def bfWeightEnergy (S:Set ℝ)(w:ℝ→ℝ)(f:ℝ→ℂ):ℝ:=∫k in S,w k*‖f k‖^2
def bfInterference (w:ℝ→ℝ)(A B:ℝ→ℂ)(t k:ℝ):ℂ:=bfUnit (2*k*t)*((w k:ℂ)*(A k*conj (B k)))
lemma bf_ray_density (w:ℝ→ℝ)(A B:ℝ→ℂ)(t k:ℝ):
    w k*‖bfRays A B t k‖^2=w k*‖A k‖^2+w k*‖B k‖^2+2*(bfInterference w A B t k).re:=by
  rw[bfRays,bfPair_sq,bfInterference]
  rw[show bfUnit (2*k*t)*((w k:ℂ)*(A k*conj (B k)))=(w k:ℂ)*(bfUnit (2*(k*t))*(A k*conj (B k))) by rw[mul_assoc (2:ℝ)];ring];simp only[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];ring
lemma bf_inter_int {S:Set ℝ}(MS:MeasurableSet S){w:ℝ→ℝ}(W:Measurable w)(P:∀k∈S,0≤w k){A B:ℝ→ℂ}(MA:Measurable A)(MB:Measurable B)
    (HA:IntegrableOn (fun k=>w k*‖A k‖^2) S)(HB:IntegrableOn (fun k=>w k*‖B k‖^2) S)(t:ℝ):
    IntegrableOn (bfInterference w A B t) S:=by
  have M:Measurable (bfInterference w A B t):=by unfold bfInterference;apply Measurable.mul (bfUnit_meas.comp (by fun_prop)) ((Complex.continuous_ofReal.measurable.comp W).mul (MA.mul (Complex.continuous_conj.measurable.comp MB)))
  apply (HA.add HB).mono' M.aestronglyMeasurable;filter_upwards[ae_restrict_mem (μ:=volume) MS] with k K
  change ‖bfInterference w A B t k‖≤w k*‖A k‖^2+w k*‖B k‖^2;rw[bfInterference,norm_mul,bfUnit_norm,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P k K),norm_mul,Complex.norm_conj,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (P k K);nlinarith [sq_nonneg (‖A k‖-‖B k‖),sq_nonneg ‖A k‖,sq_nonneg ‖B k‖]
lemma bf_rays_energy {S:Set ℝ}(MS:MeasurableSet S){w:ℝ→ℝ}(W:Measurable w)(P:∀k∈S,0≤w k){A B:ℝ→ℂ}(MA:Measurable A)(MB:Measurable B)
    (HA:IntegrableOn (fun k=>w k*‖A k‖^2) S)(HB:IntegrableOn (fun k=>w k*‖B k‖^2) S)(t:ℝ):
    bfWeightEnergy S w (bfRays A B t)=bfWeightEnergy S w A+bfWeightEnergy S w B+2*(∫k in S,bfInterference w A B t k).re:=by
  have I:=bf_inter_int MS W P MA MB HA HB t
  unfold bfWeightEnergy;simp_rw[bf_ray_density]
  have D:IntegrableOn (fun k=>w k*‖A k‖^2+w k*‖B k‖^2) S:=HA.add HB
  have R:IntegrableOn (fun k=>2*(bfInterference w A B t k).re) S:=I.re.const_mul 2
  rw[integral_add D R,integral_add HA HB,integral_const_mul,show (∫k in S,(bfInterference w A B t k).re)=(∫k in S,bfInterference w A B t k).re from integral_re I]
lemma bf_inter_escape (S:Set ℝ)(MS:MeasurableSet S)(w:ℝ→ℝ)(A B:ℝ→ℂ):
    Tendsto (fun t:ℝ=>∫k in S,bfInterference w A B t k) atTop (𝓝 0):=by
  let g:=fun k:ℝ=>(w k:ℂ)*(A k*conj (B k))
  apply (bf_fourier_escape (S.indicator g)).congr';filter_upwards with t
  rw[←integral_indicator MS];apply integral_congr_ae;filter_upwards with k
  by_cases K:k∈S <;> simp [K,bfInterference,g]
/-- Global spectral theorem: the weight may be any absolutely continuous
nonnegative weight, with no band limit or pointwise amplitude bound. -/
theorem finite_energy_dephasing {S:Set ℝ}(MS:MeasurableSet S){w:ℝ→ℝ}(W:Measurable w)(P:∀k∈S,0≤w k){A B:ℝ→ℂ}(MA:Measurable A)(MB:Measurable B)
    (HA:IntegrableOn (fun k=>w k*‖A k‖^2) S)(HB:IntegrableOn (fun k=>w k*‖B k‖^2) S):
    Tendsto (fun t:ℝ=>bfWeightEnergy S w (bfRays A B t)) atTop (𝓝 (bfWeightEnergy S w A+bfWeightEnergy S w B)):=by
  have R:=Complex.continuous_re.continuousAt.tendsto.comp (bf_inter_escape S MS w A B)
  have Q:Tendsto (fun t:ℝ=>2*(∫k in S,bfInterference w A B t k).re) atTop (𝓝 0):=by simpa using R.const_mul 2
  have L:=(tendsto_const_nhds (f:=atTop) (x:=bfWeightEnergy S w A+bfWeightEnergy S w B)).add Q
  apply (show Tendsto (fun t:ℝ=>bfWeightEnergy S w A+bfWeightEnergy S w B+2*(∫k in S,bfInterference w A B t k).re) atTop (𝓝 (bfWeightEnergy S w A+bfWeightEnergy S w B)) by simpa using L).congr'
  exact Eventually.of_forall fun t=>(bf_rays_energy MS W P MA MB HA HB t).symm
#print axioms finite_energy_dephasing
end
end AdS4CFT3.Scalar.Thermal
