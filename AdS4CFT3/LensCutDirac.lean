import AdS4CFT3.LensUnsignedZeta
/-! From the complex-power (upper argument +π on the negative axis)
spectral Dirichlet series to its zeta regularized determinant. -/
noncomputable section
namespace AdS4CFT3.LensCutDirac
open LensDiracBasis LensDiracSpectrum RPSevenMellinSum LensParityPhase
def turn (s:ℂ):ℂ:=Complex.exp (-(Real.pi:ℂ)*Complex.I*s)
def cut (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ):ℂ:=
   ((1+turn s)*LensUnsignedZeta.Z k t R s+(1-turn s)*LensEtaImages.eta k t R s)/2
def mult (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (d:ℕ) (b:Bool):ℂ:=
   Module.finrank ℂ (eigenSpace k t R (frequency R (d,b)))
def det (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):ℂ:=Complex.exp (-deriv (cut k t R) 0)

theorem neglog (a:ℝ) (h:0<a):Complex.log (-(a:ℂ))=Complex.log (a:ℂ)+(Real.pi:ℂ)*Complex.I:=by
  change Complex.log ((-a:ℝ):ℂ)=_
  simp only [Complex.log,Complex.norm_real,Real.norm_eq_abs,abs_neg,Complex.arg_ofReal_of_neg (neg_lt_zero.mpr h),Complex.arg_ofReal_of_nonneg h.le,Complex.ofReal_zero,zero_mul,add_zero]
theorem npow (a:ℝ) (h:0<a) (s:ℂ):(-(a:ℂ))^(-s)=turn s*(a:ℂ)^(-s):=by
  have hn:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h.ne'
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hn),Complex.cpow_def_of_ne_zero hn,neglog a h,turn,←Complex.exp_add];congr 1;ring

theorem mode_term (d:ℕ) {R:ℝ} (h:0<R) (s:ℂ) (b:Bool):((frequency R (d,b)):ℂ)^(-s)=
    (if b then turn s else 1)*((R:ℂ)/(mass d:ℂ))^s:=by
  have hrate:0<mass d/R:=div_pos (mass_pos _) h
  have pos:((mass d/R:ℝ):ℂ)^(-s)=((R:ℂ)/(mass d:ℂ))^s:=by
    rw [show (R:ℂ)/(mass d:ℂ)=(((mass d/R:ℝ):ℂ))⁻¹ by push_cast;rw [inv_div]]
    rw [Complex.cpow_neg,Complex.inv_cpow_ofReal_nonneg hrate.le]
  cases b
  · simpa [frequency,mass] using pos
  · have e:(frequency R (d,true):ℂ)= -((mass d/R:ℝ):ℂ):=by simp [frequency,mass,neg_div];ring
    simp only [if_true];rw [e,npow _ hrate,pos]

theorem dirichlet (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R) {s:ℂ} (hs:7<s.re):HasSum
    (fun d:ℕ=>mult k t R d false*((frequency R (d,false)):ℂ)^(-s)+mult k t R d true*((frequency R (d,true)):ℂ)^(-s)) (cut k t R s):=by
  have H:=(((LensUnsignedZeta.dirichlet k t h hs).mul_left (1+turn s)).add ((LensEtaImages.dirichlet k t h hs).mul_left (1-turn s))).mul_right (1/2)
  convert H using 1
  · funext d;rw [mode_term d h s false,mode_term d h s true];simp only [Bool.false_eq_true,if_false,if_true];unfold mult LensUnsignedZeta.actual LensEtaImages.actual;ring
  · unfold cut;ring

theorem derivative (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R):deriv (cut k t R) 0=
    deriv (LensUnsignedZeta.Z k t R) 0+(Real.pi:ℂ)*Complex.I*LensEtaImages.eta k t R 0/2:=by
  have A:=(LensUnsignedZeta.regular k t h (s:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).hasDerivAt
  have B:=(LensEtaImages.analytic k t h (s:=0) (by norm_num)).hasDerivAt
  have C:HasDerivAt turn (-(Real.pi:ℂ)*Complex.I) 0:=by
    change HasDerivAt (fun x:ℂ=>Complex.exp ((-(Real.pi:ℂ)*Complex.I)*x)) _ (0:ℂ)
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul (-(Real.pi:ℂ)*Complex.I)).cexp
  have H:=((((hasDerivAt_const 0 (1:ℂ)).add C).mul A).add (((hasDerivAt_const 0 (1:ℂ)).sub C).mul B)).div_const 2
  change deriv (fun s:ℂ=>((1+turn s)*LensUnsignedZeta.Z k t R s+(1-turn s)*LensEtaImages.eta k t R s)/2) 0=_
  calc
    _ = _ := H.deriv
    _ = _ := by simp [turn,LensUnsignedZeta.zero];ring

theorem factors (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R):
    det k t R=Complex.exp (-deriv (LensUnsignedZeta.Z k t R) 0)*phase k t R:=by
  rw [det,derivative k t h,phase,←Complex.exp_add];congr 1;ring
end AdS4CFT3.LensCutDirac
#print axioms AdS4CFT3.LensCutDirac.dirichlet
#print axioms AdS4CFT3.LensCutDirac.factors
