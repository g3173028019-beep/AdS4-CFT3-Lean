import AdS4CFT3.StripEdgeLaw
/-! # True finite-rank partition and joint eigenvalue law at the strip edge
The Abel-regularized Vandermonde integral has a nonzero order-N
radial divergence. The scaled eigenvalues jointly tend, even on every
fixed measurable test set, to independent unit exponentials. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def w (T:ℝ):=1-1/T
lemma admissible {T:ℝ} (hT:1≤T):|w T|<1:=by
  have h:0<T:=by linarith
  have h1:0<1/T:=by positivity
  have h2:1/T≤1:=(div_le_one h).mpr hT
  unfold w;exact abs_lt.mpr ⟨by linarith,by linarith⟩
def rescale {n:ℕ}(T:ℝ)(x:Vec n):Vec n:=(2*T)⁻¹ • x
lemma change_variables {k n:ℕ} (hk:0<k) {T:ℝ} (hT:0<T) (a:ℝ) (f:Vec n→ℝ):
    ((2*T)^n)⁻¹*(∫x:Vec n,f (rescale T x)*Mixed.mask (w T) a k x)
       =coef k n a*(∫y:Vec n,f y*shape k a T y):=by
  let F(x:Vec n):=f (rescale T x)*Mixed.mask (w T) a k x
  have hJ:=Measure.integral_comp_smul_of_nonneg volume F (2*T) (hR:=by positivity)
  rw [Module.finrank_pi,Fintype.card_fin,smul_eq_mul] at hJ
  change ((2*T)^n)⁻¹*(∫x:Vec n,F x)=_
  rw [←hJ,←integral_const_mul];apply integral_congr_ae;apply Eventually.of_forall;intro y
  change f (rescale T (dil T y))*Mixed.mask (w T) a k (dil T y)=_
  rw [show rescale T (dil T y)=y by unfold dil rescale;rw [smul_smul,inv_mul_cancel₀ (by positivity),one_smul],w,chart hk hT.ne'];ring
def coeff (k n:ℕ) (a:ℝ):=((2*π*(k:ℝ)*cosh a)⁻¹)^n/(n.factorial:ℝ)
lemma partition_chart {k:ℕ} (hk:0<k) (n:ℕ) {T:ℝ} (hT:0<T) (a:ℝ):
    Mixed.Z (w T) a k n/T^n=coeff k n a*(∫y:Vec n,shape k a T y):=by
  have H:=change_variables hk hT a (fun _:Vec n=>1)
  simp only [one_mul] at H
  have he:(2:ℝ)^n*coef k n a/(n.factorial:ℝ)=coeff k n a:=by
    unfold coef coeff;rw [←mul_assoc,←mul_pow,←mul_pow];congr 2;field_simp [(cosh_pos _).ne'];ring
  rw [←he,Mixed.Z]
  rw [show (2^n*coef k n a/(n.factorial:ℝ))*(∫y:Vec n,shape k a T y)=(2^n/(n.factorial:ℝ))*(coef k n a*(∫y:Vec n,shape k a T y)) by ring,←H,mul_pow]
  field_simp <;> ring
theorem partition_pole {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ):
    Tendsto (fun T:ℝ=>(Mixed.sourceZ k n m (Complex.I*(w T))).re/T^n) atTop (𝓝 (coeff k n (LDP.a m))):=by
  have H:=(mass_limit hk n (LDP.a m)).const_mul (coeff k n (LDP.a m))
  rw [mul_one] at H;apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have hw:=admissible hT
  rw [Mixed.source_eq hk n m (by simpa [Complex.mul_im] using hw),Mixed.positive_fredholm hk,Complex.ofReal_re,partition_chart hk n (by linarith:0<T)];rfl
lemma coef_pos {k:ℕ} (hk:0<k) (n:ℕ) (a:ℝ):0<coef k n a:=by unfold coef;positivity
def expect (k n:ℕ) (m T:ℝ) (f:Vec n→ℝ):=∫x:Vec n,f (rescale T x) ∂LDP.law k n m (w T)
lemma expectation_chart {k:ℕ} (hk:0<k) (n:ℕ) {T:ℝ} (hT:1≤T) (m:ℝ) (f:Vec n→ℝ):
    expect k n m T f=(∫y:Vec n,f y*shape k (LDP.a m) T y)/(∫y:Vec n,shape k (LDP.a m) T y):=by
  let a:=LDP.a m
  have hpos:0<T:=by linarith
  have hw:=admissible hT
  have hg:=LDP.raw_pos hk n m hw
  have hc:Measurable (fun x:Vec n=>ENNReal.ofReal (Mixed.mask (w T) a k x/LDP.raw k n m (w T))):=
    ENNReal.measurable_ofReal.comp ((Mixed.mask_cont hk _ _ n).div_const _).measurable
  unfold expect LDP.law
  rw [integral_withDensity_eq_integral_toReal_smul hc (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Mixed.nonneg hk _ _ _) hg.le),smul_eq_mul]
  have he(x:Vec n):Mixed.mask (w T) (LDP.a m) k x/LDP.raw k n m (w T)*f (rescale T x)=(f (rescale T x)*Mixed.mask (w T) a k x)/LDP.raw k n m (w T):=by dsimp [a];ring
  change (∫x:Vec n,(Mixed.mask (w T) (LDP.a m) k x/LDP.raw k n m (w T))*f (rescale T x))=_
  simp_rw [he]
  rw [integral_div,LDP.raw_eq]
  have hf:=change_variables hk hpos a f
  have h1:=change_variables hk hpos a (fun _:Vec n=>1)
  simp only [one_mul] at h1
  have H:=congrArg₂ (·/·) hf h1
  rwa [mul_div_mul_left _ _ (by positivity),mul_div_mul_left _ _ (coef_pos hk n a).ne'] at H
theorem independent_exponentials {k:ℕ} (hk:0<k) (n:ℕ) (m:ℝ) (f:Vec n→ℝ) (hf:Measurable f) {C:ℝ} (hC:∀y,|f y|≤C):
    Tendsto (fun T=>expect k n m T f) atTop (𝓝 (∫y:Vec n,f y*limitD y)):=by
  have H:=(integral_test hk n (LDP.a m) f hf hC).div (mass_limit hk n (LDP.a m)) one_ne_zero
  rw [div_one] at H;apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;exact (expectation_chart hk n hT m f).symm
end AdS4CFT3.MassGas.Edge
