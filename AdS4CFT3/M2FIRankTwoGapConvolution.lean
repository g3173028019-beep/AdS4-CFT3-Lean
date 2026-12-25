import AdS4CFT3.M2FIRankTwoIntrinsicKernel
/-! # Genuine insertion in the two-eigenvalue mirror density
At level one the ordered Gaussian contractions depend on the relative
coordinate t through sech² t.  We insert its m-th power in the actual
hyperbolic-Cauchy kernel *before* integration.  A uniform integration
by parts gives a convolution of a (2m+1)-st sech power and the logistic
density, and preserves the complex FI center phase exactly. -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo
open Oscillatory QuantumGas
open Real MeasureTheory Filter Set
open scoped Topology
def gapSlice (m:ℕ)(s t:ℝ):ℝ:=tanh t^2/(cosh s+cosh t)*(sech t)^(2*m)
def oddOrder (m:ℕ):ℕ:=2*m+1
def unscaled (m:ℕ)(p:ℝ):ℂ:=∫s:ℝ,char p s*((∫t:ℝ,gapSlice m s t:ℝ):ℂ)

theorem odd_positive (m:ℕ):0<oddOrder m:=by unfold oddOrder;omega

theorem kernel_even (q:ℕ)(t:ℝ):kernel q (-t)=kernel q t:=by simp [kernel,sech]

theorem weighted_gap_derivative (m:ℕ)(s t:ℝ):
    (oddOrder m:ℝ)*gapSlice m s t= -(slope (oddOrder m) t*swing s t):=by
  exact intrinsic_gap_source m s t

theorem bounded_logistic_factor {q:ℕ}(hq:0<q)(s d:ℝ):
    Integrable (fun t:ℝ=>kernel q t*thermalSquare (s+d*t)):=by
  apply (kernel_integrable hq).mono'
    ((kernel_cont q).mul (thermal_continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
  apply Eventually.of_forall;intro t
  change ‖kernel q t*thermalSquare (s+d*t)‖≤kernel q t
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (kernel_pos _ _) (thermal_positive _))]
  simpa using mul_le_mul_of_nonneg_left (thermal_le_one (s+d*t)) (kernel_pos q t).le

theorem times_bounded_V {f:ℝ→ℝ}(hf:Integrable f)(s:ℝ):Integrable (f*swing s):=by
  have cV:Continuous (swing s):=continuous_iff_continuousAt.mpr (fun t=>(split_derivative s t).continuousAt)
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul cV.aestronglyMeasurable)
  apply Eventually.of_forall;intro t;rw [Pi.mul_apply,norm_mul]
  simpa only [mul_one,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (swing_bound s t) (norm_nonneg (f t))

theorem convolve_gap (m:ℕ)(s:ℝ):
    (oddOrder m:ℝ)*(∫t:ℝ,gapSlice m s t)=
      2*(∫t:ℝ,kernel (oddOrder m) t*thermalSquare (s-t)):=by
  let q:=oddOrder m
  have hq:0<q:=odd_positive m
  have hP:Integrable (fun t:ℝ=>kernel q t*thermalSquare (s+t)):=by
    simpa using bounded_logistic_factor hq s 1
  have hM:Integrable (fun t:ℝ=>kernel q t*thermalSquare (s-t)):=by
    simpa [sub_eq_add_neg] using bounded_logistic_factor hq s (-1)
  have hW:Integrable (kernel q*splitDensity s):=by
    simpa only [Pi.mul_def,Pi.add_def,splitDensity,mul_add] using hP.add hM
  have parts:=integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _=>kernel_deriv q t) (fun t _=>split_derivative s t) hW
    (times_bounded_V (slope_integrable hq) s) (times_bounded_V (kernel_integrable hq) s)
  have symmetry:(∫t:ℝ,kernel q t*thermalSquare (s+t))=∫t:ℝ,kernel q t*thermalSquare (s-t):=by
    have reflected:=integral_neg_eq_self (fun t:ℝ=>kernel q t*thermalSquare (s+t)) volume
    simpa only [kernel_even,←sub_eq_add_neg] using reflected.symm
  rw [←integral_const_mul]
  simp_rw [weighted_gap_derivative,integral_neg]
  change -(∫t:ℝ,slope q t*swing s t)=_
  rw [←parts];simp_rw [splitDensity,mul_add]
  rw [integral_add hP hM,symmetry];ring

/-- Fourier convolution with the actual logistic density, for arbitrary
even/odd integrable f; nonnegativity, used only in the Fubini majorant,
is supplied by the exact hyperbolic power. -/
theorem transform_convolution {q:ℕ}(hq:0<q)(p:ℝ):
    (∫s:ℝ,char p s*((∫t:ℝ,kernel q t*thermalSquare (s-t):ℝ):ℂ))=
      fourier (kernel q) p*fourier thermalSquare p:=by
  let f (s t:ℝ):ℂ:=char p s*((kernel q t*thermalSquare (s-t):ℝ):ℂ)
  have cf:Continuous (Function.uncurry f):=by
    unfold f Function.uncurry
    exact (char_cont.comp (continuous_const.prodMk continuous_fst)).mul
      (Complex.continuous_ofReal.comp (((kernel_cont q).comp continuous_snd).mul
        (thermal_continuous.comp (continuous_fst.sub continuous_snd))))
  have hint:=(measurePreserving_prod_sub_swap (volume:Measure ℝ) volume).integrable_comp_of_integrable
    ((kernel_integrable hq).mul_prod thermal_integrable)
  have hi:Integrable (Function.uncurry f) (volume.prod volume):=by
    apply hint.mono' cf.aestronglyMeasurable;apply Eventually.of_forall;rintro ⟨s,t⟩
    simp [Function.uncurry,f,char_norm,Real.norm_eq_abs,abs_of_pos (kernel_pos _ _),
      abs_of_pos (thermal_positive _)]
  have he (s t:ℝ):f s t=(char p t*(kernel q t:ℂ))*(char p (s-t)*(thermalSquare (s-t):ℂ)):=by
    have hc:char p s=char p t*char p (s-t):=by unfold char;rw [←Complex.exp_add];congr 1;push_cast;ring
    dsimp only [f];rw [hc];push_cast;ring
  have inner (t:ℝ):(∫s:ℝ,f s t)=(char p t*(kernel q t:ℂ))*fourier thermalSquare p:=by
    simp_rw [he,integral_const_mul]
    rw [integral_sub_right_eq_self (fun s:ℝ=>char p s*(thermalSquare s:ℂ)) t];rfl
  have inline (s:ℝ):char p s*((∫t:ℝ,kernel q t*thermalSquare (s-t):ℝ):ℂ)=∫t:ℝ,f s t:=by
    rw [←integral_complex_ofReal];unfold f;rw [integral_const_mul]
  simp_rw [inline];rw [integral_integral_swap hi]
  simp_rw [inner,integral_mul_const];rfl

theorem inserted_transform (m:ℕ)(p:ℝ):
    (oddOrder m:ℂ)*unscaled m p=2*(fourier (kernel (oddOrder m)) p*fourier thermalSquare p):=by
  have weighted(s:ℝ):
      (oddOrder m:ℂ)*(char p s*((∫t:ℝ,gapSlice m s t:ℝ):ℂ))=
      2*(char p s*((∫t:ℝ,kernel (oddOrder m) t*thermalSquare (s-t):ℝ):ℂ)):=by
    have e:=congrArg ((↑):ℝ→ℂ) (convolve_gap m s)
    push_cast at e;linear_combination char p s*e
  unfold unscaled;rw [←integral_const_mul];simp_rw [weighted]
  rw [integral_const_mul,transform_convolution (odd_positive m)]

#print axioms inserted_transform
end AdS4CFT3.M2FIRankTwo
