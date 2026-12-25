import AdS4CFT3.ScalarRobinGaussian
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual finite-dimensional Gaussian laws for spectrally regulated
boundary point-time/L²-space packets.  The regulator is exp(-εE) on each
mass-energy component.  It is needed at coincident time for part of the
BF window. The cross-reflection calculation is unregulated in the limit. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ComplexOrder ENNReal BigOperators
noncomputable section

variable {ι P:Type*}[Fintype ι]

/-- The unreflected Euclidean OU kernel for one energy is positive in
every finite sample. No probability axiom is necessary: its Gram kernel
is the measure of intersections of the intervals (0,exp(2Et)]. -/
theorem stationary_exponential_psd {E:ℝ}(hE:0<E)(τ:ι→ℝ):
    Matrix.PosSemidef (Matrix.of fun i j=>exp (-E*|τ i-τ j|)) := by
  let r:=fun i=>exp (2*E*τ i);let d:=fun i=>exp (-E*τ i)
  let S:=fun i=>Ioc (0:ℝ) (r i)
  have G:=posSemidef_matrix_measure_inter (μ:=volume) (s:=S) (fun _=>measurableSet_Ioc) (fun _=>by unfold S;finiteness)
  have hOU (i j:ι):d i*d j*volume.real (S i∩S j)=exp (-E*|τ i-τ j|):=by
    have he:S i∩S j=Ioc 0 (min (r i) (r j)):=by ext t; simp only[S,mem_inter_iff,mem_Ioc,le_min_iff];tauto
    rw[he,Real.volume_real_Ioc_of_le (le_min (exp_pos _).le (exp_pos _).le),sub_zero]
    by_cases hij:τ i≤τ j
    · have hr:r i≤r j:=exp_le_exp.mpr (mul_le_mul_of_nonneg_left hij (by positivity))
      rw[min_eq_left hr,abs_of_nonpos (sub_nonpos.mpr hij)]
      unfold d r;rw[←exp_add,←exp_add];congr 1;ring
    · have hj:(τ j)≤τ i:=le_of_not_ge hij
      have hr:r j≤r i:=exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj (by positivity))
      rw[min_eq_right hr,abs_of_nonneg (sub_nonneg.mpr hj)]
      unfold d r;rw[←exp_add,←exp_add];congr 1;ring
  have H:=(posSemidef_vecMulVec_star_self d).hadamard G
  have ee:Matrix.of (fun i j=>exp (-E*|τ i-τ j|))=(vecMulVec (star d) d).hadamard (Matrix.of fun i j=>volume.real (S i∩S j)):=by
    ext i j;exact (hOU i j).symm
  rw[ee];exact H

variable [MeasurableSpace P]

private theorem real_integral_psd {ν:Measure P}{Z:P→Matrix ι ι ℝ}
    (hI:∀i j,Integrable (fun p=>Z p i j) ν)(hP:∀ᵐ p ∂ν,(Z p).PosSemidef):
    Matrix.PosSemidef (Matrix.of fun i j=>∫p,Z p i j ∂ν) := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr;constructor
  · apply Matrix.ext;intro i j
    change (∫p,Z p j i ∂ν)=∫p,Z p i j ∂ν
    apply integral_congr_ae;filter_upwards [hP] with p hp;exact congrFun (congrFun hp.1 i) j
  · intro a
    have h(i j:ι):Integrable (fun p=>star (a i)*(Z p i j*a j)) ν:=((hI i j).mul_const _).const_mul _
    have e:star a ⬝ᵥ (Matrix.of fun i j=>∫p,Z p i j ∂ν) *ᵥ a=∫p,star a ⬝ᵥ (Z p)*ᵥ a ∂ν:=by
      simp only[Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,Pi.star_apply]
      rw[integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>h i j))]
      simp_rw[integral_finsetSum _ (fun j _=>h _ j),integral_const_mul,integral_mul_const]
    rw[e];exact integral_nonneg_of_ae (hP.mono (fun p hp=>hp.dotProduct_mulVec_nonneg a))

theorem regulated_time_psd {s f c q ε:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(he:0<ε)(τ:ι→ℝ):
    Matrix.PosSemidef (Matrix.of fun i j=>timeKernel s f c q (ε+|τ i-τ j|)) := by
  let Z:=fun t:ℝ=>Matrix.of (fun i j=>timeIntegrand s f c q t (ε+|τ i-τ j|))
  apply real_integral_psd (Z:=Z) (ν:=volume.restrict (Ioi 0))
  · intro i j;exact timeIntegrand_slice hs ht hf hc hq (add_pos_of_pos_of_nonneg he (abs_nonneg _))
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht'
    let E:=massEnergy q t;have hE:0<E:=sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq ht')
    let w:=density s f c t*exp (-E*ε)/(2*E)
    have hw:0≤w:=div_nonneg (mul_nonneg (density_pos hs ht hc ht' f).le (exp_pos _).le) (by positivity)
    have H:=(stationary_exponential_psd hE τ).smul hw
    have eq:Z t=w • Matrix.of (fun i j=>exp (-E*|τ i-τ j|)):=by
      ext i j;change density s f c t*(exp (-E*abs (ε+|τ i-τ j|))/(2*E))=w*exp (-E*|τ i-τ j|)
      rw[abs_of_pos (add_pos_of_pos_of_nonneg he (abs_nonneg _)),mul_add,exp_add];unfold w;ring
    rw[eq];exact H

def regulatedCov (ν:Measure P)(s f c ε:ℝ)(q:P→ℝ)(τ:ι→ℝ)(a:ι→P→ℝ):Matrix ι ι ℝ:=
  Matrix.of (fun i j=>∫p,a i p*a j p*timeKernel s f c (q p) (ε+|τ i-τ j|) ∂ν)

theorem regulated_covariance_psd {ν:Measure P}{s f c ε:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(he:0<ε)
    {q:P→ℝ}(hq:Measurable q)(hn:∀p,0≤q p)(τ:ι→ℝ)(a:ι→P→ℝ)(ha:∀i,MemLp (a i) 2 ν):
    (regulatedCov ν s f c ε q τ a).PosSemidef := by
  let Z:=fun p=>Matrix.of (fun i j=>a i p*a j p*timeKernel s f c (q p) (ε+|τ i-τ j|))
  apply real_integral_psd (Z:=Z)
  · intro i j
    have H:=packet_entry_integrable hs ht hf hc hq hn (add_pos_of_pos_of_nonneg he (abs_nonneg (τ i-τ j))) (ha i).ofReal (ha j).ofReal
    have Hr:=H.re
    apply Hr.congr;filter_upwards with p
    change ((conj (a i p:ℂ))*(a j p:ℂ)*(timeKernel s f c (q p) (ε+|τ i-τ j|):ℂ)).re=_
    simp only[Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_re];rfl
  · exact Eventually.of_forall (fun p=>(posSemidef_vecMulVec_star_self (fun i=>a i p)).hadamard (regulated_time_psd hs ht hf hc (hn p) he τ))

/-- This is a genuine centered probability measure on EuclideanSpace for
the finite family of regulated real boundary observables, not a symbol
named "Gaussian" with an assigned formal expectation. -/
def packetGaussian [DecidableEq ι](ν:Measure P)(s f c ε:ℝ)(q:P→ℝ)(τ:ι→ℝ)(a:ι→P→ℝ):Measure (EuclideanSpace ℝ ι):=
  multivariateGaussian 0 (regulatedCov ν s f c ε q τ a)

theorem packetGaussian_char [DecidableEq ι]{ν:Measure P}{s f c ε:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(he:0<ε)
    {q:P→ℝ}(hq:Measurable q)(hn:∀p,0≤q p)(τ:ι→ℝ)(a:ι→P→ℝ)(ha:∀i,MemLp (a i) 2 ν)(u:EuclideanSpace ℝ ι):
    charFun (packetGaussian ν s f c ε q τ a) u=Complex.exp (-(u ⬝ᵥ (regulatedCov ν s f c ε q τ a)*ᵥ u:ℝ)/2) := by
  unfold packetGaussian
  rw[charFun_multivariateGaussian (regulated_covariance_psd hs ht hf hc he hq hn τ a ha)]
  simp;ring_nf

#print axioms regulated_covariance_psd
#print axioms packetGaussian_char
end
end AdS4CFT3.Scalar.RobinSpectral
