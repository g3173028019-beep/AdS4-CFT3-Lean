import AdS4CFT3.M2ThreeGapMoments
/-! # All odd mirror Fourier kernels for ordered multi-site M2 observables -/
namespace AdS4CFT3.M2OddGapFourier
noncomputable section
open MeasureTheory Complex M2RankThreeFourier M2RankThreeMeasure M2RankThreeMixed M2GapFourierAll
open scoped ComplexConjugate BigOperators
/-- The multiplier ±tanh is integrated by a *one-sided* beta recurrence, not by analytic
continuation across any Fourier singularity. -/
lemma real_shift (x:ℝ):Real.exp x*(Real.cosh x)⁻¹=1+Real.tanh x:=by
  rw [←Real.cosh_add_sinh,Real.tanh_eq_sinh_div_cosh];field_simp [(Real.cosh_pos x).ne']
lemma tanh_kernel (m:ℕ) (v:ℂ) (x:ℝ):(Real.tanh x:ℂ)*ker m v x=ker (m+1) (v+1) x-ker m v x:=by
  have h:=congrArg Complex.ofReal (real_shift x)
  simp only [ofReal_mul,ofReal_inv,ofReal_add,ofReal_exp,ofReal_one] at h
  unfold ker;rw [add_mul,one_mul,Complex.exp_add,pow_succ]
  linear_combination -(Complex.exp (v*x)*((Real.cosh x:ℂ)⁻¹)^m)*h
lemma shift_ratio (m:ℕ) (v:ℂ) (hv:|v.re|<((m+1:ℕ):ℝ)):
    (∫x:ℝ,ker (m+2) (v+1) x)=(((m+1:ℕ):ℂ)+v)/((m+1:ℕ):ℂ)*(∫x:ℝ,ker (m+1) v x):=by
  have h':|(v+1).re|<((m+2:ℕ):ℝ):=by
    rw [abs_lt] at hv ⊢;simp only [add_re,one_re];push_cast at *;constructor <;>linarith [hv.1,hv.2]
  have ha:A (m+1) v≠0:=by
    have hpos:0<(A (m+1) v).re:=by simp only [A,div_ofNat_re,add_re,natCast_re];linarith [(abs_lt.mp hv).1]
    intro he;rw [he] at hpos;simp at hpos
  have hA:A (m+2) (v+1)=A (m+1) v+1:=by unfold A;push_cast;ring
  have hB:B (m+2) (v+1)=B (m+1) v:=by unfold B;push_cast;ring
  have hg1:Gamma (((m+1:ℕ):ℂ))=(m.factorial:ℂ):=by push_cast;exact Complex.Gamma_nat_eq_factorial m
  have hg2:Gamma (((m+2:ℕ):ℂ))=((m+1).factorial:ℂ):=by convert Complex.Gamma_nat_eq_factorial (m+1) using 1 <;>push_cast <;>ring
  rw [bilateral_beta h',bilateral_beta hv,hA,hB,Complex.Gamma_add_one _ ha,hg2,hg1,Nat.factorial_succ]
  have hm:(m:ℂ)+1≠0:=by exact_mod_cast (show m+1≠0 by omega)
  have hf:((m.factorial:ℕ):ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero m
  unfold A;push_cast;rw [show m+2=(m+1)+1 from rfl,pow_succ];field_simp [hm,hf] <;>ring
lemma side_int {m:ℕ}{v:ℂ} (hv:|v.re|<((m+1:ℕ):ℝ)):
    Integrable (fun x:ℝ=>(Real.tanh x:ℂ)*ker (m+1) v x):=by
  have h':|(v+1).re|<((m+2:ℕ):ℝ):=by
    have u:=abs_lt.mp hv;rw [abs_lt];simp only [add_re,one_re];push_cast at *;constructor <;>linarith [u.1,u.2]
  simp_rw [tanh_kernel];exact (fint h').sub (fint hv)
theorem sideband {m:ℕ}{v:ℂ} (hv:|v.re|<((m+1:ℕ):ℝ)):
    (∫x:ℝ,(Real.tanh x:ℂ)*ker (m+1) v x)=v/((m+1:ℕ):ℂ)*(∫x:ℝ,ker (m+1) v x):=by
  have h':|(v+1).re|<((m+2:ℕ):ℝ):=by
    have u:=abs_lt.mp hv;rw [abs_lt];simp only [add_re,one_re];push_cast at *;constructor <;>linarith [u.1,u.2]
  simp_rw [tanh_kernel]
  rw [integral_sub (fint h') (fint hv),shift_ratio m v hv]
  have hm:((m+1:ℕ):ℂ)≠0:=by exact_mod_cast (show m+1≠0 by omega)
  field_simp [hm];ring
def oddMid (m:ℕ) (x:ℝ):ℝ:=Real.tanh x*mid m x
@[fun_prop] lemma tanh_cont : Continuous Real.tanh:=by rw [show Real.tanh=(fun x=>Real.sinh x/Real.cosh x) from funext Real.tanh_eq_sinh_div_cosh];exact Real.continuous_sinh.div Real.continuous_cosh (fun x=>(Real.cosh_pos x).ne')
lemma bounded_tanh (x:ℝ):‖Real.tanh x‖≤1:=(Real.abs_tanh_lt_one x).le
lemma m_int (m:ℕ):Integrable (oddMid m):=by
  have hc:Continuous (oddMid m):=by unfold oddMid mid;fun_prop
  apply (mid_int m).mono' hc.aestronglyMeasurable
  exact .of_forall fun x=>by rw [oddMid,norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (bounded_tanh _)).trans_eq (Real.norm_of_nonneg (mul_nonneg (Sb _).1.le (pow_nonneg (Sb _).1.le _)))
def imagI (n:ℕ) (q:ℝ):ℝ:=(vp q*(ip n q)).im/((n+1:ℕ):ℝ)
lemma odd_ladder (n:ℕ) (q:ℝ):F (oddMid (n+1)) q+F (oddMid n) q=(2*imagI n q:ℝ)*I:=by
  have hP:|(vp q).re|<((n+1:ℕ):ℝ):=by rw [vpRe];push_cast;norm_num;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hM:|(vm q).re|<((n+1:ℕ):ℝ):=by norm_num [vm,Complex.add_re,Complex.mul_re];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hz(x:ℝ):phase q x*(oddMid (n+1) x:ℂ)+phase q x*(oddMid n x:ℂ)=
      (Real.tanh x:ℂ)*ker (n+1) (vp q) x+(Real.tanh x:ℂ)*ker (n+1) (vm q) x:=by
    unfold oddMid;simp only [ofReal_mul];linear_combination (Real.tanh x:ℂ)*wrap q x n
  unfold F;rw [←integral_add (phase_int (m_int _) q) (phase_int (m_int _) q)]
  simp_rw [hz];rw [integral_add (side_int hP) (side_int hM),sideband hP,sideband hM,paired_strip]
  change vp q/((n+1:ℕ):ℂ)*ip n q+vm q/((n+1:ℕ):ℂ)*conj (ip n q)=(2*imagI n q:ℝ)*I
  have hv:vm q= -conj (vp q):=by unfold vp vm;rw [map_add,map_div₀,map_one,map_ofNat,map_mul,Complex.conj_I,Complex.conj_ofReal];ring
  let z:=vp q*ip n q
  have hne:((n+1:ℕ):ℝ)≠0:=by exact_mod_cast (show n+1≠0 by omega)
  have tmpl (w:ℂ) (m:ℝ) (hm:m≠0):(w-conj w)/(m:ℂ)=((2*w.im/m:ℝ):ℂ)*I:=by
    have hw:w-conj w=(2*w.im:ℝ)*I:=by apply Complex.ext <;>simp <;>ring
    rw [hw];push_cast;ring
  rw [hv];dsimp only [imagI]
  calc _=(z-conj z)/(((n+1:ℕ):ℝ):ℂ):=by dsimp only [z];rw [map_mul];push_cast;ring
       _=_:=by rw [tmpl z _ hne];dsimp [z];push_cast;ring
def oddLeg (n:ℕ) (x:ℝ):ℝ:=Real.tanh x*leg n x
theorem odd_gap (n:ℕ) (q:ℝ):F (oddLeg n) q=((2*(imagI n q-imagI (n+1) q):ℝ):ℂ)*I:=by
  have h(x:ℝ):oddLeg n x=oddMid n x-oddMid (n+2) x:=by unfold oddLeg oddMid;rw [←mul_sub,same];unfold leg mid g;ring
  have he:F (oddLeg n) q=F (oddMid n) q-F (oddMid (n+2)) q:=by unfold F;simp_rw [h,ofReal_sub,mul_sub];exact integral_sub (phase_int (m_int _) q) (phase_int (m_int _) q)
  rw [he];have a:=odd_ladder n q;have b:=odd_ladder (n+1) q
  push_cast at *;linear_combination a-b
open Polynomial
def vL (n:ℕ):CP:=cpMul vPair (ladderP n)
def imC (n:ℕ):RP:=C (1/((n+1:ℕ):ℚ))*(vL n).2
def imS (n:ℕ):RP:=C (((-1:ℚ)^n)/((n+1:ℕ):ℚ))*(vL n).1
lemma imag_polynomial (n:ℕ) (q:ℝ):imagI n q=
    rr q*(pe q (imC n)*Cc q+pe q (imS n)*Ss q):=by
  have h:vp q*ip n q=(rr q:ℂ)*ze q (vL n)*base n q:=by
    rw [all_bilateral,vL,cmul,z_v];ring
  have ec:((-1:ℂ)^n)=(((-1:ℝ)^n:ℝ):ℂ):=by push_cast;rfl
  have hr:((-1:ℂ)^n).re=(-1:ℝ)^n:=by rw [ec];rfl
  have hi:((-1:ℂ)^n).im=0:=by rw [ec];rfl
  unfold imagI;rw [h];simp [imC,imS,base,ze,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,hr,hi];ring
def oddP (n:ℕ):CP:=(C 2*(imC n-imC (n+1)),C 2*(imS n-imS (n+1)))
def oddNumerator (n:ℕ) (q:ℝ):ℝ:=pe q (oddP n).1*Cc q+pe q (oddP n).2*Ss q
theorem odd_transform (n:ℕ) (q:ℝ):
    F (oddLeg n) q=((rr q*oddNumerator n q:ℝ):ℂ)*I:=by
  rw [odd_gap];congr 2;rw [imag_polynomial,imag_polynomial];simp [oddNumerator,oddP];ring
#print axioms sideband
#print axioms odd_transform

end
end AdS4CFT3.M2OddGapFourier

