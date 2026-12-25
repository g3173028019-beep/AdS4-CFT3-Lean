import AdS4CFT3.ThermalStripContour
import AdS4CFT3.ThermalCFTMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Holomorphic thermal Wightman strip and uniform bounds for real primary
dimension. Factorization before taking noninteger powers fixes the branch by
continuation from the positive half-period correlator. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

def stripCosh (z:ℂ):ℂ:=2*Complex.cosh (z/2)
def stripBlock (d:ℝ)(z:ℂ):ℂ:=(stripCosh z)^(((-d):ℝ):ℂ)
def stripPrimary (d r:ℝ)(z:ℂ):ℂ:=stripBlock d (z+(r:ℂ))*stripBlock d (z-(r:ℂ))
def stripIntegrand (d r ω:ℝ)(z:ℂ):ℂ:=Complex.exp (I*(ω:ℂ)*z)*stripPrimary d r z

lemma stripCosh_real (t y:ℝ):(stripCosh (stripZ t y)).re=twocosh t*Real.cos (y/2):=by
  have E:stripZ t y/2=((t/2:ℝ):ℂ)+((y/2:ℝ):ℂ)*I:=by unfold stripZ;push_cast;ring
  rw[stripCosh,E,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,←Complex.ofReal_cosh,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_sin];simp only[twocosh,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat];ring

lemma cos_margin {b y:ℝ}(hb:0≤b)(hp:b<Real.pi)(hy:|y|≤b):0<Real.cos (b/2) ∧ Real.cos (b/2)≤Real.cos (y/2):=by
  constructor
  · apply Real.cos_pos_of_mem_Ioo;constructor <;> linarith [Real.pi_pos]
  · rw[←Real.cos_abs (y/2),abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith)

lemma stripBlock_diff (d:ℝ){z:ℂ}(h:|z.im|<Real.pi):DifferentiableAt ℂ (stripBlock d) z:=by
  have C:= (cos_margin (abs_nonneg z.im) h (le_refl _)).1
  have J:0<(stripCosh z).re:=by
    have Z:stripZ z.re z.im=z:=Complex.re_add_im z
    rw[←Z,stripCosh_real];apply mul_pos (twocosh_pos _) _;simpa only[←Real.cos_abs (z.im/2),abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] using C
  apply DifferentiableAt.cpow_const (c:=((-d:ℝ):ℂ)) _ (Complex.mem_slitPlane_iff.mpr (Or.inl J));unfold stripCosh;fun_prop

lemma stripBlock_bound {d b y:ℝ}(hd:0<d)(hb:0≤b)(hp:b<Real.pi)(hy:|y|≤b)(t:ℝ):
    ‖stripBlock d (stripZ t y)‖≤(Real.cos (b/2))^(-d)*(twocosh t)^(-d):=by
  obtain ⟨C,D⟩:=cos_margin hb hp hy
  have J:Real.cos (b/2)*twocosh t≤‖stripCosh (stripZ t y)‖:=by
    apply le_trans _ (Complex.re_le_norm _);rw[stripCosh_real,mul_comm _ (twocosh t)];exact mul_le_mul_of_nonneg_left D (twocosh_pos _).le
  unfold stripBlock;rw[Complex.norm_cpow_real,←Real.mul_rpow C.le (twocosh_pos _).le];exact Real.rpow_le_rpow_of_nonpos (mul_pos C (twocosh_pos _)) J (by linarith)

lemma shifted_args (t y r:ℝ):stripZ t y+(r:ℂ)=stripZ (t+r) y ∧ stripZ t y-(r:ℂ)=stripZ (t-r) y:=by unfold stripZ;push_cast;constructor <;> ring
lemma stripPhase_norm (ω t y:ℝ):‖Complex.exp (I*(ω:ℂ)*stripZ t y)‖=Real.exp (-ω*y):=by rw[Complex.norm_exp];congr 1;simp [Complex.mul_re,Complex.mul_im] <;> ring

def stripConstant (d ω b:ℝ):ℝ:=Real.exp (|ω| * b)*((Real.cos (b/2))^(-d))^2
lemma stripConstant_pos {d ω b:ℝ}(hb:0≤b)(hp:b<Real.pi):0<stripConstant d ω b:=by unfold stripConstant;have C:=(cos_margin hb hp (y:=0) (by simpa using hb)).1;positivity

/-- Uniform in the imaginary time, with the whole positive centre-line
kernel as majorant, not only a bound for a fixed point. -/
theorem primary_bound {d b y:ℝ}(hd:0<d)(hb:0≤b)(hp:b<Real.pi)(hy:|y|≤b)(r t:ℝ):
    ‖stripPrimary d r (stripZ t y)‖≤(Real.cos (b/2)^(-d))^2*((twocosh (t+r))^(-d)*(twocosh (t-r))^(-d)):=by
  rw[stripPrimary,norm_mul,(shifted_args t y r).1,(shifted_args t y r).2]
  have A:=stripBlock_bound hd hb hp hy (t+r);have B:=stripBlock_bound hd hb hp hy (t-r)
  calc _≤_:=mul_le_mul A B (norm_nonneg _) ((norm_nonneg _).trans A)
       _=_:=by ring

lemma stripIntegrand_bound {d b y:ℝ}(hd:0<d)(hb:0≤b)(hp:b<Real.pi)(hy:|y|≤b)(ω r t:ℝ):
    ‖stripIntegrand d r ω (stripZ t y)‖≤stripConstant d ω b*((twocosh (t+r))^(-d)*(twocosh (t-r))^(-d)):=by
  rw[stripIntegrand,norm_mul,stripPhase_norm];have E:-ω*y≤|ω| * b :=by
    calc -ω*y≤abs (-ω*y):=le_abs_self _
         _=|ω| * |y|:=by rw[abs_mul,abs_neg]
         _≤_:=mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have A:=Real.exp_le_exp.mpr E;have B:=primary_bound hd hb hp hy r t
  calc _≤_:=mul_le_mul A B (norm_nonneg _) (Real.exp_pos _).le
       _=_:=by unfold stripConstant;ring

lemma stripIntegral_diff (d r ω:ℝ){z:ℂ}(hz:|z.im|<Real.pi):DifferentiableAt ℂ (stripIntegrand d r ω) z:=by
  have A:DifferentiableAt ℂ (fun z:ℂ=>stripBlock d (z+(r:ℂ))) z:=(stripBlock_diff d (z:=z+(r:ℂ)) (by simpa using hz)).comp (x:=z) (f:=fun w=>w+(r:ℂ)) (by fun_prop)
  have B:DifferentiableAt ℂ (fun z:ℂ=>stripBlock d (z-(r:ℂ))) z:=(stripBlock_diff d (z:=z-(r:ℂ)) (by simpa using hz)).comp (x:=z) (f:=fun w=>w-(r:ℂ)) (by fun_prop)
  exact (show DifferentiableAt ℂ (fun w:ℂ=>Complex.exp (I*(ω:ℂ)*w)) z by fun_prop).mul (A.mul B)

lemma block_real (d t:ℝ):stripBlock d (t:ℂ)=Complex.ofReal ((twocosh t)^(-d)):=by
  have E:stripCosh (t:ℂ)=Complex.ofReal (twocosh t):=by unfold stripCosh twocosh;push_cast;ring
  rw[stripBlock,E,←Complex.ofReal_cpow (twocosh_pos _).le]
lemma center_primary (d r t:ℝ):stripPrimary d r (t:ℂ)=Complex.ofReal ((2*(Real.cosh r+Real.cosh t))^(-d)):=by
  rw[stripPrimary,←Complex.ofReal_add,←Complex.ofReal_sub,block_real,block_real,←Complex.ofReal_mul,←Real.mul_rpow (twocosh_pos _).le (twocosh_pos _).le,cosh_lightcone,add_comm (Real.cosh t) (Real.cosh r)]

#print axioms primary_bound
end
end AdS4CFT3.Scalar.Thermal
