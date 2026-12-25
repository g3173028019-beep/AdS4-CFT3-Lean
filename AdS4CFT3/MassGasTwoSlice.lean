import AdS4CFT3.MassGasLogistic

/-! # Convolution reduction of the interacting two-body Cauchy kernel

The same real-variable integration by parts works for k=1 and k=2;
there is no contour prescription or division by sinh at t=0. -/
noncomputable section
namespace AdS4CFT3.MassGas.Two
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Set Filter
open scoped Topology

def H (a t:ℝ) := (a+cosh t)⁻¹
def J (a t:ℝ) := -sinh t/(a+cosh t)^2
def V (s t:ℝ) := sigmoid (s+t)-sigmoid (s-t)
def W (s t:ℝ) := logistic (s+t)+logistic (s-t)
def slice (a s t:ℝ) := (sinh t/(a+cosh t))^2/(cosh s+cosh t)

lemma Hpos {a:ℝ} (ha:0≤a) (t:ℝ) : 0<H a t := by unfold H;positivity
lemma Hcont {a:ℝ} (ha:0≤a) : Continuous (H a) := by unfold H;fun_prop (disch:=intros;positivity)
lemma Hderiv {a:ℝ} (ha:0≤a) (t:ℝ) : HasDerivAt (H a) (J a t) t := by
  change HasDerivAt (fun x:ℝ=>(a+cosh x)⁻¹) (-sinh t/(a+cosh t)^2) t
  exact ((hasDerivAt_cosh t).const_add a).inv (show a+cosh t≠0 by positivity)
lemma Hneg (a t:ℝ) : H a (-t)=H a t := by simp [H]
lemma Hzero (t:ℝ) : H 0 t=2*boltz (2*t) := by simp [H,boltz];ring
lemma Hint {a:ℝ} (ha:0≤a) : Integrable (H a) := by
  have h0 : Integrable (H 0) := by
    simp_rw [show H 0=(fun t:ℝ=>2*boltz (2*t)) by funext t;exact Hzero t]
    exact ((integrable_comp_mul_left_iff boltz (R:=2) (by norm_num)).2 boltz_integrable).const_mul 2
  apply h0.mono' (Hcont ha).aestronglyMeasurable
  apply Eventually.of_forall;intro t
  rw [Real.norm_eq_abs,abs_of_pos (Hpos ha t)];unfold H
  apply inv_anti₀ (by positivity);linarith
lemma Jbound {a:ℝ} (ha:0≤a) (t:ℝ) : |J a t|≤H a t := by
  have h:0<a+cosh t := by positivity
  rw [J,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos h),H]
  apply (div_le_iff₀ (sq_pos_of_pos h)).mpr
  calc |sinh t| ≤ a+cosh t := by linarith [abs_sinh_lt_cosh (x:=t)]
       _ = _ := by field_simp
lemma Vident (s t:ℝ) : V s t=sinh t/(cosh s+cosh t) := by
  unfold V
  rw [sigmoid_def,sigmoid_def,sinh_eq,cosh_eq,cosh_eq,neg_add_rev,neg_sub,exp_sub,exp_add,
    exp_neg,exp_neg]
  have hs:=exp_pos s;have ht:=exp_pos t
  field_simp;ring
lemma Vderiv (s t:ℝ) : HasDerivAt (V s) (W s t) t := by
  have h:=((hasDerivAt_sigmoid (s+t)).comp t ((hasDerivAt_id t).const_add s)).sub
    ((hasDerivAt_sigmoid (s-t)).comp t ((hasDerivAt_id t).const_sub s))
  change HasDerivAt (fun x:ℝ=>sigmoid (s+x)-sigmoid (s-x)) _ t
  convert! h using 1
  unfold W logistic;ring
lemma Vbound (s t:ℝ) : |V s t|≤1 := by
  unfold V;rw [abs_le];constructor <;> linarith [sigmoid_pos (s+t),sigmoid_lt_one (s+t),sigmoid_pos (s-t), sigmoid_lt_one (s-t)]
lemma Wbound (s t:ℝ) : |W s t|≤2 := by
  rw [W,abs_of_pos (add_pos (logistic_pos _) (logistic_pos _))]
  linarith [logistic_le (s+t),logistic_le (s-t)]
lemma sliceJ {a:ℝ} (ha:0≤a) (s t:ℝ) : slice a s t= -(J a t*V s t) := by
  rw [slice,J,Vident];field_simp [show a+cosh t≠0 by positivity,show cosh s+cosh t≠0 by positivity]
lemma int_Hlog {a:ℝ} (ha:0≤a) (s:ℝ) (e:ℝ) :
    Integrable (fun t:ℝ=>H a t*logistic (s+e*t)) := by
  apply (Hint ha).mono' (((Hcont ha).mul (continuous_logistic.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
  apply Eventually.of_forall;intro t
  change ‖H a t*logistic (s+e*t)‖≤H a t
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (Hpos ha _) (logistic_pos _))]
  simpa using mul_le_mul_of_nonneg_left (logistic_le (s+e*t)) (Hpos ha t).le

/-- Slicewise identity obtained by a globally justified integration by parts. -/
theorem convolution {a:ℝ} (ha:0≤a) (s:ℝ) :
    (∫t:ℝ,slice a s t)=2*∫t:ℝ,H a t*logistic (s-t) := by
  have hP : Integrable (fun t:ℝ=>H a t*logistic (s+t)) := by simpa using int_Hlog ha s 1
  have hM : Integrable (fun t:ℝ=>H a t*logistic (s-t)) := by simpa [sub_eq_add_neg] using int_Hlog ha s (-1)
  have cV : Continuous (V s) := continuous_iff_continuousAt.mpr fun t=>(Vderiv s t).continuousAt
  have cJ : Continuous (J a) := by unfold J;fun_prop (disch:=intros;positivity)
  have hjv : Integrable (J a * V s) := by
    apply (Hint ha).mono' (cJ.mul cV).aestronglyMeasurable;apply Eventually.of_forall;intro t
    change ‖J a t*V s t‖≤H a t
    rw [Real.norm_eq_abs,abs_mul];simpa using mul_le_mul_of_nonneg (Jbound ha t) (Vbound s t) (abs_nonneg _) zero_le_one
  have huv : Integrable (H a * V s) := by
    apply (Hint ha).mono' ((Hcont ha).mul cV).aestronglyMeasurable;apply Eventually.of_forall;intro t
    change ‖H a t*V s t‖≤H a t;rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Hpos ha _)]
    simpa using mul_le_mul_of_nonneg_left (Vbound s t) (Hpos ha _).le
  have huw : Integrable (H a*W s) := by
    simpa only [Pi.mul_def,Pi.add_def,W,mul_add] using hP.add hM
  have hip:=integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _=>Hderiv ha t) (fun t _=>Vderiv s t) huw hjv huv
  have hs : (∫t:ℝ,H a t*logistic (s+t))=∫t:ℝ,H a t*logistic (s-t) := by
    have h := integral_neg_eq_self (fun t:ℝ=>H a t*logistic (s+t)) volume
    simpa only [Hneg,←sub_eq_add_neg] using h.symm
  simp_rw [sliceJ ha,integral_neg,←hip,W,mul_add,integral_add hP hM,hs];ring

/-- Fourier transform of the actual convolution, including complete Fubini justification. -/
theorem slice_fourier {a:ℝ} (ha:0≤a) (p:ℝ) :
    (∫s:ℝ,char p s*((∫t:ℝ,slice a s t : ℝ):ℂ)) =
      2*(∫t:ℝ,(H a t:ℂ)*char p t)*(∫s:ℝ,(logistic s:ℂ)*char p s) := by
  let f (s t:ℝ):ℂ := char p s*((H a t*logistic (s-t):ℝ):ℂ)
  have cf : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry; exact (char_cont.comp (continuous_const.prodMk continuous_fst)).mul
      (Complex.continuous_ofReal.comp (((Hcont ha).comp continuous_snd).mul (continuous_logistic.comp (continuous_fst.sub continuous_snd))))
  have hint := (measurePreserving_prod_sub_swap (volume:Measure ℝ) volume).integrable_comp_of_integrable ((Hint ha).mul_prod logistic_int)
  have hf : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply hint.mono' cf.aestronglyMeasurable;apply Eventually.of_forall;rintro ⟨s,t⟩
    simp [Function.uncurry,f,char_norm,Real.norm_eq_abs,abs_of_pos (Hpos ha t),abs_of_pos (logistic_pos _)]
  have he (t s:ℝ) : f s t=((H a t:ℂ)*char p t)*((logistic (s-t):ℂ)*char p (s-t)) := by
    have hc : char p s = char p t*char p (s-t) := by unfold char;rw [←Complex.exp_add];congr 1;push_cast;ring
    dsimp only [f];rw [hc];push_cast;ring
  have hslice (s:ℝ) : char p s*((∫t:ℝ,slice a s t : ℝ):ℂ)=2*∫t:ℝ,f s t := by
    rw [convolution ha,Complex.ofReal_mul,←integral_complex_ofReal]
    dsimp only [f];rw [integral_const_mul];push_cast;ring
  simp_rw [hslice,integral_const_mul]
  rw [integral_integral_swap hf]
  have hinner (t:ℝ) : (∫s:ℝ,f s t)=((H a t:ℂ)*char p t)*(∫s:ℝ,(logistic s:ℂ)*char p s) := by
    simp_rw [he t,integral_const_mul]
    rw [integral_sub_right_eq_self (fun s:ℝ=>(logistic s:ℂ)*char p s) t]
  simp_rw [hinner,integral_mul_const];ring

end AdS4CFT3.MassGas.Two
