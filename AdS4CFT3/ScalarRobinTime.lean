import AdS4CFT3.ScalarRobinThreshold
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Temporal Euclidean reconstruction of the finite-coupling scalar two-point
function from its positive mass continuum. The forward Fourier transform
avoids assuming that the UV momentum-space kernel is integrable. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def phase (ω τ:ℝ):ℂ:=Complex.exp (-(ω:ℂ)*τ*Complex.I)
def massiveTime (E τ:ℝ):ℝ:=exp (-E*|τ|)/(2*E)
def massEnergy (q t:ℝ):ℝ:=√(q+t)
def timeIntegrand (s f c q t τ:ℝ):ℝ:=density s f c t*massiveTime (massEnergy q t) τ
def timeKernel (s f c q τ:ℝ):ℝ:=∫t in Ioi (0:ℝ),timeIntegrand s f c q t τ

theorem phase_norm (ω τ:ℝ):‖phase ω τ‖=1 := by simp[phase,Complex.norm_exp]

private theorem massive_mass {E:ℝ}(hE:0<E): (∫τ:ℝ,massiveTime E τ)=1/E^2 := by
  unfold massiveTime;rw[integral_div,show (∫τ:ℝ,exp (-E*|τ|))=2*∫τ in Ioi (0:ℝ),exp (-E*τ) from integral_comp_abs (f:=fun x:ℝ=>exp (-E*x)),integral_exp_mul_Ioi (by linarith)];simp only[mul_zero,exp_zero];field_simp

theorem massiveTime_integrable {E:ℝ}(hE:0<E):Integrable (massiveTime E) :=
  Integrable.of_integral_ne_zero ((massive_mass hE).trans_ne (one_div_ne_zero (pow_ne_zero _ hE.ne')))

theorem massiveTime_nonneg {E:ℝ}(hE:0<E)(τ:ℝ):0≤massiveTime E τ :=
  (div_pos (exp_pos _) (by positivity)).le

private theorem massiveTime_Fourier {E:ℝ}(hE:0<E)(ω:ℝ):
    (∫τ:ℝ,phase ω τ*(massiveTime E τ:ℂ))=(1/(E^2+ω^2):ℝ) := by
  let P:ℝ→ℂ:=fun τ=>phase ω τ*(massiveTime E τ:ℂ)
  let Z:ℂ:=(E:ℂ)+(ω:ℂ)*Complex.I
  let W:ℂ:=(E:ℂ)-(ω:ℂ)*Complex.I
  have hz:0<Z.re:=by simpa[Z] using hE
  have hw:0<W.re:=by simpa[W] using hE
  have hip:Integrable P:=(massiveTime_integrable hE).mono' (by unfold P phase massiveTime;fun_prop) (Eventually.of_forall (fun τ=>by
    simp only[P,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (massiveTime_nonneg hE τ),le_rfl]))
  have cutP(τ:ℝ)(hτ:τ∈Ioi (0:ℝ)):P τ=Complex.exp (-Z*τ)/(2*(E:ℂ)) := by
    unfold P phase massiveTime;rw[abs_of_pos hτ,Complex.ofReal_div,Complex.ofReal_exp];push_cast
    rw[mul_div_assoc',←Complex.exp_add];congr 2;unfold Z;ring
  have cutM(τ:ℝ)(hτ:τ∈Iic (0:ℝ)):P τ=Complex.exp (W*τ)/(2*(E:ℂ)) := by
    unfold P phase massiveTime;rw[abs_of_nonpos hτ,Complex.ofReal_div,Complex.ofReal_exp];push_cast
    rw[mul_div_assoc',←Complex.exp_add];congr 2;unfold W;ring
  change (∫τ:ℝ,P τ)=_
  rw[←integral_add_compl measurableSet_Ioi hip,compl_Ioi,setIntegral_congr_fun measurableSet_Ioi cutP,setIntegral_congr_fun measurableSet_Iic cutM,integral_div,integral_div,
    integral_exp_mul_complex_Ioi (by simpa using hz),integral_exp_mul_complex_Iic hw]
  simp only[Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have hn:Z≠0:=by intro h;rw[h,Complex.zero_re] at hz;exact (lt_irrefl _ hz)
  have hm:W≠0:=by intro h;rw[h,Complex.zero_re] at hw;exact (lt_irrefl _ hw)
  have hprod:Z*W=(E^2+ω^2:ℝ):=by unfold Z W;push_cast;ring_nf;rw[Complex.I_sq];ring
  have hsum:Z+W=2*(E:ℂ):=by unfold Z W;ring
  have he:(E:ℂ)≠0:=by exact_mod_cast hE.ne'
  rw[Complex.ofReal_div,Complex.ofReal_one,←hprod];field_simp[hn,hm,he];linear_combination hsum

theorem timeIntegrand_meas {s:ℝ}(hs:0<s)(f c q:ℝ):Measurable (fun p:ℝ×ℝ=>timeIntegrand s f c q p.1 p.2) := by
  unfold timeIntegrand massiveTime massEnergy
  exact ((density_measurable s f c).comp measurable_fst).mul (by fun_prop)

theorem timeIntegrand_product {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q):
  Integrable (fun p:ℝ×ℝ=>timeIntegrand s f c q p.1 p.2) ((volume.restrict (Ioi 0)).prod volume) := by
  apply (integrable_prod_iff (timeIntegrand_meas hs f c q).aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht'
    exact (massiveTime_integrable (sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq ht'))).const_mul _
  · apply (Stieltjes_nonneg hs ht hf hc hq).1.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht'
    have hE:0<massEnergy q t:=sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq ht')
    have hr:=density_pos hs ht hc ht' f
    simp_rw [timeIntegrand,Real.norm_of_nonneg (mul_nonneg hr.le (massiveTime_nonneg hE _)),integral_const_mul,massive_mass hE]
    rw[show (massEnergy q t)^2=q+t from Real.sq_sqrt (add_pos_of_nonneg_of_pos hq ht').le];ring

/-- The reconstructed temporal kernel is L¹ even when the frequency
representation is not; equality in L¹ does not assign the contact value. -/
theorem timeKernel_integrable {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q):Integrable (timeKernel s f c q) :=
  (timeIntegrand_product hs ht hf hc hq).swap.integral_prod_left

theorem timeKernel_Fourier {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(ω:ℝ):
    (∫τ:ℝ,phase ω τ*(timeKernel s f c q τ:ℂ))=(1/(f+c*(q+ω^2)^s):ℝ) := by
  let P:=fun (t τ:ℝ)=>phase ω τ*(timeIntegrand s f c q t τ:ℂ)
  have hP:Integrable (Function.uncurry P) ((volume.restrict (Ioi 0)).prod volume) := by
    apply (timeIntegrand_product hs ht hf hc hq).norm.mono'
    · exact ((by unfold phase;fun_prop:Measurable (fun p:ℝ×ℝ=>phase ω p.2)).mul
        (Complex.measurable_ofReal.comp (timeIntegrand_meas hs f c q))).aestronglyMeasurable
    · exact Eventually.of_forall (fun p=>by change ‖phase ω p.2*(timeIntegrand s f c q p.1 p.2:ℂ)‖≤‖timeIntegrand s f c q p.1 p.2‖;rw[norm_mul,phase_norm,one_mul,Complex.norm_real])
  calc
    _ = ∫τ:ℝ,∫t in Ioi (0:ℝ),P t τ := by
      apply integral_congr_ae;filter_upwards with τ;simp only[P,timeKernel,integral_const_mul,integral_complex_ofReal]
    _ = ∫t in Ioi (0:ℝ),∫τ:ℝ,P t τ := (integral_integral_swap hP).symm
    _ = ∫t in Ioi (0:ℝ),((density s f c t/(q+ω^2+t):ℝ):ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi;intro t ht'
      have hE:0<massEnergy q t:=sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq ht')
      have he(tau:ℝ):P t tau=(density s f c t:ℂ)*(phase ω tau*(massiveTime (massEnergy q t) tau:ℂ)):=by unfold P timeIntegrand;push_cast;ring
      simp_rw[he,integral_const_mul,massiveTime_Fourier hE,show (massEnergy q t)^2=q+t from Real.sq_sqrt (add_pos_of_nonneg_of_pos hq ht').le]
      push_cast;rw[show (q:ℂ)+t+(ω:ℂ)^2=q+ω^2+t by ring];ring
    _ = _ := by rw[integral_complex_ofReal,(Stieltjes_nonneg hs ht hf hc (add_nonneg hq (sq_nonneg ω))).2]

#print axioms timeKernel_Fourier
end
end AdS4CFT3.Scalar.RobinSpectral
