import AdS4CFT3.OscillatoryFubini
/-! # Fourier modes of all powers of the rank-two gap kernel
An actual real-line integration-by-parts recurrence. The real FI phase
is kept complex throughout; positivity of a phase-twisted ensemble is
not presumed. The final rule is valid at zero frequency without a limit. -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo
open Oscillatory QuantumGas
open Real MeasureTheory Filter Set
open scoped Topology
def sech (t:ℝ):ℝ:=(cosh t)⁻¹
def kernel (q:ℕ)(x:ℝ):ℝ:=(sech x)^q
def slope (q:ℕ)(x:ℝ):ℝ:= -(q:ℝ)*tanh x*kernel q x
def curve (q:ℕ)(x:ℝ):ℝ:=(q:ℝ)^2*kernel q x-(q:ℝ)*(q+1)*kernel (q+2) x
def fourier (f:ℝ→ℝ)(p:ℝ):ℂ:=∫t:ℝ,char p t*(f t:ℂ)

theorem sech_pos (x:ℝ):0<sech x:=inv_pos.mpr (cosh_pos x)
theorem sech_cont:Continuous sech:=continuous_cosh.inv₀ (fun t=>(cosh_pos t).ne')
theorem sech_integrable:Integrable sech:=by
  have he(t:ℝ):sech t=2*boltz (2*t):=by simp [sech,boltz];ring
  have h:Integrable (fun t:ℝ=>boltz (2*t)):=
    (integrable_comp_mul_left_iff boltz (R:=2) (by norm_num)).mpr boltz_integrable
  simpa only [←funext he] using h.const_mul 2

theorem hyperbolic_unit (x:ℝ):tanh x^2+(sech x)^2=1:=by
  rw [tanh_eq_sinh_div_cosh,sech]
  field_simp [(cosh_pos x).ne']
  nlinarith [cosh_sq_sub_sinh_sq x]

theorem gap_factor_deriv (x:ℝ):HasDerivAt (sech) (-tanh x*sech x) x:=by
  apply ((hasDerivAt_cosh x).inv (cosh_pos x).ne').congr_deriv
  unfold sech;rw [tanh_eq_sinh_div_cosh];ring

theorem tanh_gap_deriv (x:ℝ):HasDerivAt tanh ((sech x)^2) x:=by
  have d:HasDerivAt (fun u:ℝ=>sinh u/cosh u)
      ((cosh x*cosh x-sinh x*sinh x)/cosh x^2) x:=
    (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos _).ne'
  have h:cosh x*cosh x-sinh x*sinh x=1:=by nlinarith [cosh_sq_sub_sinh_sq x]
  simp only [h] at d
  rw [show tanh=(fun t:ℝ=>sinh t/cosh t) from funext tanh_eq_sinh_div_cosh]
  simpa [sech,div_eq_mul_inv] using d

theorem kernel_deriv (q:ℕ)(x:ℝ):HasDerivAt (kernel q) (slope q x) x:=by
  induction q with
  | zero=>
    change HasDerivAt (fun t:ℝ=>(sech t)^0) _ x
    simpa [slope] using hasDerivAt_const x (1:ℝ)
  | succ q ih=>
    have d:=ih.mul (gap_factor_deriv x)
    change HasDerivAt (fun t:ℝ=>kernel q t*sech t) _ x at d
    rw [show kernel (q+1)=(fun t:ℝ=>kernel q t*sech t) from funext (fun t=>pow_succ _ _)]
    apply d.congr_deriv;unfold slope kernel;push_cast;rw [pow_succ];ring

theorem slope_deriv (q:ℕ)(x:ℝ):HasDerivAt (slope q) (curve q x) x:=by
  have d:=(((tanh_gap_deriv x).const_mul (-(q:ℝ))).mul (kernel_deriv q x))
  apply d.congr_deriv
  have h:=hyperbolic_unit x
  unfold slope curve kernel
  rw [pow_add];linear_combination (q:ℝ)^2*(sech x)^q*h

theorem kernel_cont (q:ℕ):Continuous (kernel q):=sech_cont.pow _
theorem slope_cont (q:ℕ):Continuous (slope q):=continuous_iff_continuousAt.mpr
  (fun x=>(slope_deriv q x).continuousAt)
theorem kernel_pos (q:ℕ)(t:ℝ):0<kernel q t:=pow_pos (sech_pos t) _
theorem sech_at_most_one (t:ℝ):sech t≤1:=by
  rw [sech,inv_le_one₀ (cosh_pos _)];exact one_le_cosh _
theorem kernel_integrable {q:ℕ}(positive:0<q):Integrable (kernel q):=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero positive.ne'
  apply sech_integrable.mono' (kernel_cont _).aestronglyMeasurable
  apply Eventually.of_forall;intro x
  rw [Real.norm_eq_abs,abs_of_pos (kernel_pos _ x),kernel,pow_succ]
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (sech_pos x).le
    (sech_at_most_one x) (n:=r)) (sech_pos x).le

theorem slope_integrable {q:ℕ}(positive:0<q):Integrable (slope q):=by
  apply ((kernel_integrable positive).const_mul (q:ℝ)).mono' (slope_cont q).aestronglyMeasurable
  apply Eventually.of_forall;intro t
  change ‖slope q t‖≤(q:ℝ)*kernel q t
  have qpos:0≤(q:ℝ):=Nat.cast_nonneg _
  rw [slope,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg qpos,abs_of_pos (kernel_pos q t)]
  have core:(q:ℝ)*|tanh t|≤(q:ℝ)*1:=mul_le_mul_of_nonneg_left (abs_tanh_lt_one t).le qpos
  rw [mul_one] at core
  exact mul_le_mul_of_nonneg_right core (kernel_pos q t).le

theorem curve_integrable {q:ℕ}(positive:0<q):Integrable (curve q):=
  ((kernel_integrable positive).const_mul _).sub
    ((kernel_integrable (q:=q+2) (by omega)).const_mul _)

theorem integrable_phased {f:ℝ→ℝ}(h:Integrable f)(p:ℝ):
    Integrable (fun x:ℝ=>char p x*(f x:ℂ)):=by
  have hc:Integrable (fun x:ℝ=>(f x:ℂ)):=Complex.ofRealCLM.integrable_comp h
  apply hc.norm.mono' (((char_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
    hc.aestronglyMeasurable)
  exact .of_forall (fun x=>by simp [char_norm])

theorem phase_deriv (p t:ℝ):HasDerivAt (char p) (((p:ℂ)*Complex.I)*char p t) t:=by
  have h:=((((hasDerivAt_id' t).const_mul p).ofReal_comp.mul_const Complex.I).cexp)
  apply h.congr_deriv;unfold char;try dsimp
  push_cast;ring

theorem fourier_deriv {f f':ℝ→ℝ}(h:∀t,HasDerivAt f (f' t) t)
    (hf:Integrable f)(hf':Integrable f')(p:ℝ):
    fourier f' p = -((p:ℂ)*Complex.I)*fourier f p:=by
  let z:=(p:ℂ)*Complex.I
  have h0:=integrable_phased hf p
  have h1:=integrable_phased hf' p
  have h2:Integrable (fun t:ℝ=>(z*char p t)*(f t:ℂ)):=by
    simpa only [mul_assoc] using h0.const_mul z
  have parts:=integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _=>phase_deriv p t)
    (fun t _=>(h t).ofReal_comp) h1 h2 h0
  simp only [mul_assoc,integral_const_mul] at parts
  unfold fourier
  simpa only [neg_mul,mul_assoc] using parts

theorem fourier_two_derivatives {q:ℕ}(hq:0<q)(p:ℝ):
    fourier (curve q) p= -(p:ℂ)^2*fourier (kernel q) p:=by
  rw [fourier_deriv (slope_deriv q) (slope_integrable hq) (curve_integrable hq),
    fourier_deriv (kernel_deriv q) (kernel_integrable hq) (slope_integrable hq)]
  linear_combination (p:ℂ)^2*fourier (kernel q) p*Complex.I_sq

theorem exact_fourier_recurrence {q:ℕ}(hq:0<q)(p:ℝ):
    (q:ℂ)*(q+1)*fourier (kernel (q+2)) p=((q:ℂ)^2+(p:ℂ)^2)*fourier (kernel q) p:=by
  have w(t:ℝ):char p t*(curve q t:ℂ)=
      (q:ℂ)^2*(char p t*(kernel q t:ℂ))-
      (q:ℂ)*(q+1)*(char p t*(kernel (q+2) t:ℂ)):=by
    unfold curve;push_cast;ring
  have a:Integrable (fun t:ℝ=>(q:ℂ)^2*(char p t*(kernel q t:ℂ))):=
    (integrable_phased (kernel_integrable hq) p).const_mul _
  have b:Integrable (fun t:ℝ=>(q:ℂ)*(q+1)*(char p t*(kernel (q+2) t:ℂ))):=
    (integrable_phased (kernel_integrable (by omega)) p).const_mul _
  have e:=fourier_two_derivatives hq p
  unfold fourier at e ⊢
  simp_rw [w] at e
  rw [integral_sub a b,integral_const_mul,integral_const_mul] at e
  linear_combination -e

#print axioms exact_fourier_recurrence
end AdS4CFT3.M2FIRankTwo
