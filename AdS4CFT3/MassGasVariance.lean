import AdS4CFT3.MassGasProbability

/-! # Finite-rank mass curvature and the actual variance

The source is m₋ in standard sphere mass conventions. Its conjugate
observable is −Σxᵢ/2 in the positive, normalized massless ensemble. The
matrix-model susceptibility is proved without any supersymmetric assumption;
the conversion to a microscopic stress charge is explicitly conditional
on the integrated supersymmetric Ward identity. -/
noncomputable section
namespace AdS4CFT3.MassGas
open Oscillatory QuantumGas Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ComplexConjugate

lemma total_neg {n : ℕ} (x : Vec n) : total (-x) = -total x := by simp [total]
lemma kernel_neg (k : ℕ) (x y : ℝ) : kernel k (-x) (-y) = kernel k x y := by
  have hw (u:ℝ) : weight k (-u)=weight k u := by simp [weight,boltz,neg_div]
  simp only [kernel,hw,show -x - -y = -(x-y) by ring,neg_div,cosh_neg]
lemma minor_neg {n : ℕ} (k : ℕ) (x : Vec n) : minor k (-x)=minor k x := by
  unfold minor; apply congrArg Matrix.det; ext i j; exact kernel_neg k (x i) (x j)

theorem total_centered {k : ℕ} (hk : 0<k) (n : ℕ) : (∫ x : Vec n,total x ∂ensemble k n)=0 := by
  rw [ensemble_integral hk]; simp only [smul_eq_mul]
  let g (x : Vec n) := (minor k x/mass k n)*total x
  have hg (x : Vec n) : g (-x)= -g x := by simp [g,total_neg,minor_neg]
  have h:=integral_neg_eq_self g volume
  simp_rw [hg,integral_neg] at h
  change (∫ x,g x)=0; linarith

lemma twist_conjugate {n : ℕ} (d:ℝ) (x:Vec n) : conj (twist d x)=twist d (-x) := by
  rw [twist,twist,char_conj,total_neg]; unfold char;push_cast;ring_nf

/-- The original complex mass partition is real for equal ranks; no
imaginary contact phase is silently discarded in taking the free energy. -/
theorem partition_real (k n : ℕ) (m : ℝ) : ((partition k n m).re:ℂ)=partition k n m := by
  apply Complex.conj_eq_iff_re.mp
  let g (x : Vec n) := twist (-m/2) x*(minor k x:ℂ)
  have h (x : Vec n) : conj (g x)=g (-x) := by simp [g,twist_conjugate,minor_neg]
  change conj ((n.factorial:ℂ)⁻¹*(∫x,g x))=_
  rw [map_mul,map_inv₀,map_natCast,←integral_conj]
  simp_rw [h,integral_neg_eq_self];rfl

lemma square_integrable {k : ℕ} (hk : 0<k) (n : ℕ) :
    Integrable (fun x : Vec n=>(observable x)^2) (ensemble k n) := by
  rw [ensemble,integrable_withDensity_iff_integrable_smul' (dens_meas hk n) (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [dens_real hk,smul_eq_mul]
  convert (moments_int hk n 2).div_const (4*mass k n) using 1
  funext x; simp only [sq_abs,observable]; ring

lemma law_L2 {k : ℕ} (hk : 0<k) (n : ℕ) : MemLp id 2 (law k n) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  rw [law,integrable_map_measure (by fun_prop) (@obs_cont n).measurable.aemeasurable]
  exact square_integrable hk n

lemma re_has {f : ℝ→ℂ} {x : ℝ} {v : ℂ} (h : HasDerivAt f v x) :
    HasDerivAt (fun t=>(f t).re) v.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

/-- Reusing Mathlib's characteristic-function derivative theorem avoids
differentiating the unregularized two-matrix integral. -/
theorem real_logchar_hessian {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {a : ℝ} (ha : 0<a) :
    deriv (deriv (fun t:ℝ => -log (a*(charFun μ t).re))) 0 = ∫ x:ℝ,x^2 ∂μ := by
  let F (t:ℝ) := a*(charFun μ t).re
  have hc : ContDiff ℝ 2 (charFun μ) := contDiff_charFun (n:=2) h2
  have hdc : ContDiff ℝ 1 (deriv (charFun μ)) := hc.deriv'
  have dh (t:ℝ) := (hc.differentiable (by norm_num) t).hasDerivAt
  have hd (t:ℝ) := (hdc.differentiable (by norm_num) t).hasDerivAt
  have H1 := congrArg Complex.re (iteratedDeriv_charFun_zero (n:=1) (h2.mono_exponent (by norm_num)))
  have Hz1 : (deriv (charFun μ) 0).re = 0 := by simpa [iteratedDeriv_one,Complex.mul_re] using H1
  have H2 := congrArg Complex.re (iteratedDeriv_charFun_zero (n:=2) h2)
  have Hz2 : (deriv (deriv (charFun μ)) 0).re = -(∫x:ℝ,x^2 ∂μ) := by
    simpa only [show 2=1+(1:ℕ) by decide,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,Nat.reduceAdd,Complex.I_sq,
      neg_one_mul,Complex.neg_re,Complex.ofReal_re] using H2
  have F0 : F 0=a := by simp [F,charFun_zero]
  have Fne : F 0≠0 := F0.trans_ne ha.ne'
  have hF (t : ℝ) : HasDerivAt F (a*(deriv (charFun μ) t).re) t := (re_has (dh t)).const_mul a
  have hF0 : HasDerivAt F 0 0 := by simpa only [Hz1,mul_zero] using hF 0
  have eq1 : deriv F=(fun t=>a*(deriv (charFun μ) t).re) := funext fun t=>(hF t).deriv
  have hF2 : HasDerivAt (deriv F) (a*(-∫x:ℝ,x^2 ∂μ)) 0 := by
    rw [eq1,←Hz2];exact (re_has (hd 0)).const_mul a
  have he : deriv (fun t=>-log (F t)) =ᶠ[𝓝 0] (fun t=> -(deriv F t/F t)) := by
    filter_upwards [hF0.continuousAt.eventually_ne Fne] with t ht
    rw [(hF t).deriv]; exact ((hF t).log ht).neg.deriv
  change deriv (deriv (fun t=>-log (F t))) 0=_
  have q : HasDerivAt (fun t=> -(deriv F t/F t)) _ 0 := (hF2.fun_div hF0 Fne).neg
  rw [he.deriv_eq,q.deriv,hF0.deriv,F0]
  field_simp [ha.ne'];ring

def free (k n : ℕ) (m : ℝ) := -log (partition k n m).re

theorem positive_near_zero {k : ℕ} (hk : 0<k) (n : ℕ) :
    ∀ᶠ m:ℝ in 𝓝 0, 0<(partition k n m).re := by
  have := law_prob hk n
  have h : Continuous (fun t:ℝ=>(fredholmCoefficient k n:ℝ)*(charFun (law k n) t).re) :=
    continuous_const.mul (Complex.continuous_re.comp continuous_charFun)
  have h0 : 0<(fredholmCoefficient k n:ℝ)*(charFun (law k n) 0).re := by simpa using fredholm_pos hk n
  filter_upwards [h.continuousAt.tendsto.eventually (Ioi_mem_nhds h0)] with m hm
  simpa [char_representation hk,Complex.mul_re] using hm

theorem susceptibility {k : ℕ} (hk : 0<k) (n : ℕ) :
    deriv (deriv (free k n)) 0=variance (@total n) (ensemble k n)/4 := by
  have := law_prob hk n
  have hf : free k n=(fun t:ℝ=> -log (fredholmCoefficient k n*(charFun (law k n) t).re)) := by
    funext t; simp [free,char_representation hk,Complex.mul_re]
  rw [hf,real_logchar_hessian (law_L2 hk n) (fredholm_pos hk n),law,
    integral_map (@obs_cont n).measurable.aemeasurable (by fun_prop),
    variance_of_integral_eq_zero (@total_cont n).measurable.aemeasurable (total_centered hk n),←integral_div]
  apply integral_congr_ae;exact .of_forall fun x=>by unfold observable;ring

/-- Integrated supersymmetric Ward bridge, stated separately from the
independent matrix-model susceptibility and probability construction. -/
def MassWard (k n : ℕ) (c : ℝ) := c=64/π^2*deriv (deriv (free k n)) 0

theorem ward_variance {k n : ℕ} (hk : 0<k) {c : ℝ} (h : MassWard k n c) :
    c=16/π^2*variance (@total n) (ensemble k n) := by
  rw [MassWard,susceptibility hk] at h; rw [h];ring

end AdS4CFT3.MassGas
