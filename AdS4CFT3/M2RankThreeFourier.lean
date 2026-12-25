import AdS4CFT3.M2RankThreeMeasure
import AdS4CFT3.ThermalCFTLines
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! # Bilateral sech moments and complex-frequency Fourier kernels
The same analytic beta integral controls the center-reduced finite-rank matrix
measure and its Fourier moments. -/
namespace AdS4CFT3.M2RankThreeFourier
noncomputable section
open MeasureTheory Set Filter Complex
open AdS4CFT3.Scalar.Thermal
open scoped BigOperators Topology ComplexConjugate
def A (m:ℕ) (v:ℂ):ℂ:=((m:ℂ)+v)/2
def B (m:ℕ) (v:ℂ):ℂ:=((m:ℂ)-v)/2
def ker (m:ℕ) (v:ℂ) (x:ℝ):ℂ:=Complex.exp (v*x)*((Real.cosh x:ℂ)⁻¹)^m
def twok (m:ℕ) (v:ℂ) (x:ℝ):ℂ:=
  Complex.exp (v*x/2)*posPower (-(m:ℂ)) (twocosh x)
lemma pull (m:ℕ) (v:ℂ) (x:ℝ):
    twok m v x=Real.exp x • betaRay (A m v) (B m v) (Real.exp x):=by
  unfold twok betaRay posPower A B
  rw [Complex.real_smul,Complex.ofReal_exp]
  simp only [←Complex.exp_add,Real.log_exp,log_cosh_factor];push_cast;congr 1;ring
lemma before (m:ℕ) (v:ℂ) (x:ℝ):ker m v x=2^m*twok m v (2*x):=by
  have h:posPower (-(m:ℂ)) (twocosh (2*x))=((twocosh (2*x):ℂ)^m)⁻¹:=by
    rw [posPower_neg,←show ((m:ℝ):ℂ)=(m:ℂ) from by simp,posPower_real _ (twocosh_pos _),Real.rpow_natCast]
    simp
  rw [ker,twok,h]
  simp only [twocosh,show 2*x/2=x by ring,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_natCast,mul_pow,mul_inv,inv_pow]
  rw [show v*(2*(x:ℂ))/2=v*x by ring]
  field_simp
lemma fint {m:ℕ} {v:ℂ} (hv:|v.re|<(m:ℝ)):Integrable (ker m v):=by
  have hA:0<(A m v).re:=by simp [A];linarith [(abs_lt.mp hv).1]
  have hB:0<(B m v).re:=by simp [B];linarith [(abs_lt.mp hv).2]
  have h:Integrable (twok m v):=by
    simp_rw [show twok m v=(fun x=>Real.exp x • betaRay (A m v) (B m v) (Real.exp x)) from funext (pull m v)]
    exact (integrable_comp_exp _).mpr (betaRay_integrable hA hB)
  have h':Integrable (fun x:ℝ=>(2:ℂ)^m*twok m v (2*x)):=(h.comp_mul_left' (by norm_num : (2:ℝ)≠0)).const_mul _
  exact h'.congr (.of_forall fun x=>(before m v x).symm)
theorem bilateral_beta {m:ℕ} {v:ℂ} (hv:|v.re|<(m:ℝ)):
    (∫x:ℝ,ker m v x)=2^m/2*(Gamma (A m v)*Gamma (B m v)/Gamma (m:ℂ)):=by
  have hA:0<(A m v).re:=by simp [A];linarith [(abs_lt.mp hv).1]
  have hB:0<(B m v).re:=by simp [B];linarith [(abs_lt.mp hv).2]
  have hAB:A m v+B m v=(m:ℂ):=by unfold A B;ring
  simp_rw [before m v];rw [integral_const_mul,Measure.integral_comp_mul_left (twok m v) 2]
  simp_rw [pull,integral_comp_exp,betaRay_value,Complex.betaIntegral_eq_Gamma_mul_div _ _ hA hB,hAB]
  norm_num [Complex.real_smul];ring
lemma reflect_one (v:ℂ):Gamma (A 1 v)*Gamma (B 1 v)=(Real.pi:ℂ)/Complex.cos (Real.pi*v/2):=by
  have e:B 1 v=1-A 1 v:=by unfold A B;push_cast;ring
  rw [e,Gamma_mul_Gamma_one_sub]
  congr 2
  rw [show (Real.pi:ℂ)*A 1 v=(Real.pi:ℂ)/2+Real.pi*v/2 by unfold A;push_cast;ring,Complex.sin_add]
  simp
lemma reflect_two {v:ℂ} (hv:v≠0):Gamma (A 2 v)*Gamma (B 2 v)=
    (v/2)*((Real.pi:ℂ)/Complex.sin (Real.pi*v/2)):=by
  have e:A 2 v=v/2+1:=by unfold A;push_cast;ring
  have b:B 2 v=1-v/2:=by unfold B;push_cast;ring
  rw [e,b,Gamma_add_one _ (div_ne_zero hv (by norm_num)),mul_assoc,Gamma_mul_Gamma_one_sub];congr 3;ring
theorem first {v:ℂ} (hv:|v.re|<1):(∫x:ℝ,ker 1 v x)=(Real.pi:ℂ)/Complex.cos (Real.pi*v/2):=by
  rw [bilateral_beta (m:=1) (by simpa using hv),reflect_one];norm_num
theorem second {v:ℂ} (hv:|v.re|<2) (hn:v≠0):(∫x:ℝ,ker 2 v x)=
    (Real.pi:ℂ)*v/Complex.sin (Real.pi*v/2):=by
  rw [bilateral_beta (m:=2) (by simpa using hv),reflect_two hn]
  norm_num [Complex.Gamma_nat_eq_factorial];ring
lemma stepAB {m:ℕ} {v:ℂ} (ha:A m v≠0) (hb:B m v≠0):
    Gamma (A (m+2) v)*Gamma (B (m+2) v)=
      (((m:ℂ)^2-v^2)/4)*(Gamma (A m v)*Gamma (B m v)):=by
  have a:A (m+2) v=A m v+1:=by unfold A;push_cast;ring
  have b:B (m+2) v=B m v+1:=by unfold B;push_cast;ring
  rw [a,b,Gamma_add_one _ ha,Gamma_add_one _ hb];unfold A B;ring
theorem third {v:ℂ} (hv:|v.re|<3) (hm:v≠ -1) (hp:v≠1):
    (∫x:ℝ,ker 3 v x)=((1-v^2)/2)*((Real.pi:ℂ)/Complex.cos (Real.pi*v/2)):=by
  have ha:A 1 v≠0:=by intro he;apply hm;unfold A at he;push_cast at he;linear_combination 2*he
  have hb:B 1 v≠0:=by intro he;apply hp;unfold B at he;push_cast at he;linear_combination -2*he
  rw [bilateral_beta (m:=3) (by simpa using hv),stepAB ha hb,reflect_one]
  norm_num [Complex.Gamma_nat_eq_factorial];ring
theorem fourth {v:ℂ} (hv:|v.re|<4) (hm:v≠ -2) (hp:v≠2) (hn:v≠0):
    (∫x:ℝ,ker 4 v x)=((4-v^2)/6)*((Real.pi:ℂ)*v/Complex.sin (Real.pi*v/2)):=by
  have ha:A 2 v≠0:=by intro he;apply hm;unfold A at he;push_cast at he;linear_combination 2*he
  have hb:B 2 v≠0:=by intro he;apply hp;unfold B at he;push_cast at he;linear_combination -2*he
  rw [bilateral_beta (m:=4) (by simpa using hv),stepAB ha hb,reflect_two hn]
  norm_num [Complex.Gamma_nat_eq_factorial];ring
open M2RankThreeMeasure (S g h j)
def phase (q x:ℝ):ℂ:=Complex.exp (I*(q:ℂ)*x)
def F (u:ℝ→ℝ) (q:ℝ):ℂ:=∫x:ℝ,phase q x*(u x:ℂ)
def mid (m:ℕ) (x:ℝ):ℝ:=S (x/2)*(S x)^m
def vp (q:ℝ):ℂ:=1/2+I*(q:ℂ)
def vm (q:ℝ):ℂ:= -1/2+I*(q:ℂ)
def t (q:ℝ):ℝ:=Real.pi*q/2
def Cc (q:ℝ):ℝ:=Real.cosh (t q)
def Ss (q:ℝ):ℝ:=Real.sinh (t q)
def Dd (q:ℝ):ℝ:=Real.cosh (Real.pi*q)
lemma phase_norm (q x:ℝ):‖phase q x‖=1:=by simp [phase,Complex.norm_exp,Complex.mul_re]
lemma phase_int {u:ℝ→ℝ} (hu:Integrable u) (q:ℝ):Integrable (fun x:ℝ=>phase q x*(u x:ℂ)):=by
  have hm:Continuous (phase q):=Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hu':Integrable (fun x:ℝ=>(u x:ℂ)):=hu.ofReal
  exact hu'.bdd_mul (c:=1) hm.aestronglyMeasurable (.of_forall fun x=>(phase_norm q x).le)
lemma mid_int (m:ℕ):Integrable (mid m):=by
  have hc:Continuous (mid m):=by unfold mid;fun_prop
  refine M2RankThreeMeasure.major_int.mono' hc.aestronglyMeasurable (.of_forall fun x=>?_ )
  have hh:=M2RankThreeMeasure.Sb x; have hg:=M2RankThreeMeasure.Sb (x/2)
  rw [mid,Real.norm_of_nonneg (mul_nonneg hg.1.le (pow_nonneg hh.1.le _))]
  exact mul_le_of_le_one_right hg.1.le (pow_le_one₀ hh.1.le hh.2)
lemma combine_mid (m:ℕ) (x:ℝ):
    mid (m+1) x+mid m x=(Real.exp (x/2)+Real.exp (-(x/2)))*S x^(m+1):=by
  have hc:=Real.cosh_two_mul (x/2);rw [show 2*(x/2)=x by ring] at hc
  have he:=Real.cosh_eq (x/2)
  have hs:=Real.cosh_sq_sub_sinh_sq (x/2)
  have hl:Real.exp (x/2)+Real.exp (-(x/2))=2*Real.cosh (x/2):=by linarith
  rw [hl];unfold mid S;rw [pow_succ,inv_pow]
  field_simp [(Real.cosh_pos x).ne',(Real.cosh_pos (x/2)).ne']
  linear_combination hc-hs
lemma wrap (q x:ℝ) (m:ℕ):phase q x*((mid (m+1) x:ℂ)+(mid m x:ℂ))=
    ker (m+1) (vp q) x+ker (m+1) (vm q) x:=by
  rw [←Complex.ofReal_add,combine_mid];simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,
    S,Complex.ofReal_inv,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  unfold phase vp vm ker
  rw [show (1/2+I*(q:ℂ))*x=I*q*x+x/2 by ring,
    show (-1/2+I*(q:ℂ))*x=I*q*x+ -(x/2) by ring,Complex.exp_add,Complex.exp_add];ring
lemma paired_strip (m:ℕ) (q:ℝ):(∫x:ℝ,ker m (vm q) x)=conj (∫x:ℝ,ker m (vp q) x):=by
  have hh(x:ℝ):ker m (vm q) x=conj (ker m (vp q) (-x)):=by
    simp only [ker,vm,vp,map_mul,map_add,map_div₀,map_one,map_ofNat,map_pow,map_inv₀,
      ←Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg,Real.cosh_neg,map_neg]
    congr 2;ring
  simp_rw [hh,integral_conj,integral_neg_eq_self]
lemma ladder (m:ℕ) (q:ℝ):F (mid (m+1)) q+F (mid m) q=
    ((2*(∫x:ℝ,ker (m+1) (vp q) x).re:ℝ):ℂ):=by
  have hP:|(vp q).re|<((m+1:ℕ):ℝ):=by simp [vp,Complex.add_re,Complex.mul_re];linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hM:|(vm q).re|<((m+1:ℕ):ℝ):=by norm_num [vm,Complex.add_re,Complex.mul_re];linarith [Nat.cast_nonneg (α:=ℝ) m]
  unfold F
  rw [←integral_add (phase_int (mid_int _) q) (phase_int (mid_int _) q)]
  simp_rw [←mul_add,wrap,integral_add (fint hP) (fint hM),paired_strip]
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.add_conj (∫x:ℝ,ker (m+1) (vp q) x)
lemma sqCD (q:ℝ):Cc q^2+Ss q^2=Dd q:=by
  rw [Dd,show Real.pi*q=2*t q by unfold t;ring,Real.cosh_two_mul];rfl
lemma cosVp (q:ℝ):Complex.cos ((Real.pi:ℂ)*vp q/2)=
    (Real.sqrt 2:ℂ)/2*((Cc q:ℂ)-(Ss q:ℂ)*I):=by
  have he:(Real.pi:ℂ)*vp q/2=((Real.pi/4:ℝ):ℂ)+(t q:ℂ)*I:=by unfold vp t;push_cast;ring
  rw [he,Complex.cos_add,Complex.cos_mul_I,Complex.sin_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    ←Complex.ofReal_sinh,←Complex.ofReal_cosh,Real.cos_pi_div_four,Real.sin_pi_div_four]
  unfold Cc Ss;push_cast;ring
lemma sinVp (q:ℝ):Complex.sin ((Real.pi:ℂ)*vp q/2)=
    (Real.sqrt 2:ℂ)/2*((Cc q:ℂ)+(Ss q:ℂ)*I):=(by
  have he:(Real.pi:ℂ)*vp q/2=((Real.pi/4:ℝ):ℂ)+(t q:ℂ)*I:=by unfold vp t;push_cast;ring
  rw [he,Complex.sin_add,Complex.cos_mul_I,Complex.sin_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    ←Complex.ofReal_sinh,←Complex.ofReal_cosh,Real.cos_pi_div_four,Real.sin_pi_div_four]
  unfold Cc Ss;push_cast;ring)
def rr (q:ℝ):ℝ:=Real.sqrt 2*Real.pi/Dd q
lemma denom (q:ℝ):(Dd q:ℂ)≠0:=by exact_mod_cast (Real.cosh_pos (Real.pi*q)).ne'
lemma zsq (q:ℝ):((Cc q:ℂ)-(Ss q:ℂ)*I)*((Cc q:ℂ)+(Ss q:ℂ)*I)=(Dd q:ℂ):=by
  calc _ = (Cc q:ℂ)^2+(Ss q:ℂ)^2:=by linear_combination -(Ss q:ℂ)^2*Complex.I_sq
       _ = _:= by exact_mod_cast sqCD q
lemma twosq:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(2:ℝ))
lemma dnform (q:ℝ): (Real.pi:ℂ)/Complex.cos ((Real.pi:ℂ)*vp q/2)=
    (rr q:ℂ)*((Cc q:ℂ)+(Ss q:ℂ)*I):=by
  rw [cosVp]
  have zn:(Cc q:ℂ)-(Ss q:ℂ)*I≠0:=left_ne_zero_of_mul (by rw [zsq];exact denom q)
  have sr:((Real.sqrt 2:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'
  apply (div_eq_iff (mul_ne_zero (div_ne_zero sr (by norm_num)) zn)).mpr
  unfold rr;push_cast;field_simp [denom q]
  linear_combination -(zsq q)*2-((Cc q:ℂ)+(Ss q:ℂ)*I)*((Cc q:ℂ)-(Ss q:ℂ)*I)*twosq
lemma dsform (q:ℝ): (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*vp q/2)=
    (rr q:ℂ)*((Cc q:ℂ)-(Ss q:ℂ)*I):=by
  rw [sinVp]
  have zn:(Cc q:ℂ)+(Ss q:ℂ)*I≠0:=right_ne_zero_of_mul (by rw [zsq];exact denom q)
  have sr:((Real.sqrt 2:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'
  apply (div_eq_iff (mul_ne_zero (div_ne_zero sr (by norm_num)) zn)).mpr
  unfold rr;push_cast;field_simp [denom q]
  linear_combination -(zsq q)*2-((Cc q:ℂ)+(Ss q:ℂ)*I)*((Cc q:ℂ)-(Ss q:ℂ)*I)*twosq
lemma vpRe (q:ℝ):(vp q).re=1/2:=by simp [vp,Complex.add_re,Complex.mul_re]
lemma vpIm (q:ℝ):(vp q).im=q:=by simp [vp,Complex.add_im,Complex.mul_im]
lemma neReal (q r:ℝ) (hr:r≠1/2):vp q≠(r:ℂ):=by intro he;apply hr;rw [←vpRe q,he];rfl
def L (m:ℕ) (q:ℝ):ℝ:=(∫x:ℝ,ker m (vp q) x).re
lemma L1 (q:ℝ):L 1 q=rr q*Cc q:=by
  unfold L;rw [first (by rw [vpRe];norm_num),dnform]
  simp [Complex.mul_re,Complex.add_re]
lemma L2 (q:ℝ):L 2 q=rr q*(Cc q/2+q*Ss q):=by
  unfold L;rw [second (by rw [vpRe];norm_num) (by simpa using neReal q 0 (by norm_num)),
    show (Real.pi:ℂ)*vp q/Complex.sin (Real.pi*vp q/2)=vp q*((Real.pi:ℂ)/Complex.sin (Real.pi*vp q/2)) by ring,dsform]
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,vpRe,vpIm];ring
lemma L3 (q:ℝ):L 3 q=rr q/2*((q^2+3/4)*Cc q+q*Ss q):=by
  unfold L;rw [third (by rw [vpRe];norm_num) (by simpa using neReal q (-1) (by norm_num))
    (by simpa using neReal q 1 (by norm_num)),dnform]
  simp [pow_two,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,vpRe,vpIm];ring
lemma L4 (q:ℝ):L 4 q=rr q/6*((q^2+15/4)*(q*Ss q+Cc q/2)-q*(Ss q/2-q*Cc q)):=by
  unfold L;rw [fourth (by rw [vpRe];norm_num) (by simpa using neReal q (-2) (by norm_num))
    (by simpa using neReal q 2 (by norm_num)) (by simpa using neReal q 0 (by norm_num)),
    show (Real.pi:ℂ)*vp q/Complex.sin (Real.pi*vp q/2)=vp q*((Real.pi:ℂ)/Complex.sin (Real.pi*vp q/2)) by ring,dsform]
  simp [pow_two,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,vpRe,vpIm];ring
lemma same (n:ℕ) (x:ℝ):mid n x-mid (n+2) x=mid n x*(Real.tanh x)^2:=by
  have he:=Real.cosh_sq_sub_sinh_sq x
  rw [Real.tanh_eq_sinh_div_cosh];unfold mid;rw [pow_add];unfold S
  field_simp [(Real.cosh_pos x).ne',(Real.cosh_pos (x/2)).ne']
  linear_combination he
lemma gap (n:ℕ) (q:ℝ):F (fun x=>mid n x-mid (n+2) x) q=
    ((2*(L (n+1) q-L (n+2) q):ℝ):ℂ):=by
  rw [show F (fun x=>mid n x-mid (n+2) x) q=F (mid n) q-F (mid (n+2)) q by
    unfold F;simp_rw [Complex.ofReal_sub,mul_sub];exact integral_sub (phase_int (mid_int _) q) (phase_int (mid_int _) q)]
  have ha:=ladder n q;have hb:=ladder (n+1) q
  change F (mid (n+1)) q+F (mid n) q=↑(2*L (n+1) q) at ha
  change F (mid (n+2)) q+F (mid (n+1)) q=↑(2*L (n+2) q) at hb
  push_cast at *;linear_combination ha-hb
def G (q:ℝ):ℝ:=Cc q-2*q*Ss q
def H (q:ℝ):ℝ:=(1/4-q^2)*Cc q+q*Ss q
def J (q:ℝ):ℝ:=(q^2/2+1/8)*Cc q-q*(q^2/3+1/12)*Ss q
theorem transform_g (q:ℝ):F g q=((rr q*G q:ℝ):ℂ):=by
  have he:g=(fun x=>mid 0 x-mid (0+2) x):=by funext x;rw [same];simp [g,mid]
  rw [he,gap];norm_num [L1,L2,G];push_cast;ring
theorem transform_h (q:ℝ):F h q=((rr q*H q:ℝ):ℂ):=by
  have he:h=(fun x=>mid 1 x-mid (1+2) x):=by funext x;rw [same];simp [h,g,mid];ring
  rw [he,gap];norm_num [L2,L3,H];push_cast;ring
theorem transform_j (q:ℝ):F j q=((rr q*J q:ℝ):ℂ):=by
  have he:j=(fun x=>mid 2 x-mid (2+2) x):=by funext x;rw [same];simp [j,g,mid];ring
  rw [he,gap];norm_num [L3,L4,J];push_cast;ring
#print axioms bilateral_beta
#print axioms transform_g
#print axioms transform_h
#print axioms transform_j
end
end AdS4CFT3.M2RankThreeFourier

