import AdS4CFT3.MABJMGradient
/-! Actual second derivatives of the SU(3)-invariant real scalar
potential at the Warner vacuum. Derivatives of the first-gradient
functions, not a mass matrix inferred only from a BPS flow. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set

def x0 : ℝ:=1/3
def f0:ℝ:=ft warner x0
def g0:ℝ:=fx warner x0
def h0:ℝ:=htD warner
def Vtt:ℝ:= (3*f0^2+4*x0/(1-x0)^2*h0^2+9*W warner x0*f0/(1-warner^2))/2
def Vtx:ℝ:= (3*f0*g0+9*W warner x0*g0/(1-warner^2))/2
def Vxx:ℝ:=3*g0^2/2

theorem IR_domain:0<1-warner^2 ∧ x0∈Ioo 0 1:=by
  have t:=warner_range
  refine ⟨?_,by norm_num [x0]⟩
  nlinarith [mul_pos (show 0<1+warner by linarith [t.1]) (show 0<1-warner by linarith [t.2])]

theorem wt_t_IR:HasDerivAt (fun t=>wt t x0) (-3*f0/(1-warner^2)) warner:=by
  have A:=f_t warner_abs (X:=x0) (by norm_num [x0])
  have B:=((hasDerivAt_id' warner).pow 2).const_sub 1
  have C:HasDerivAt (fun t=>-3*F t x0/(1-t^2)) _ warner:=(A.const_mul (-3)).fun_div B IR_domain.1.ne'
  have e:F warner x0=0:=superpotential_zero_factors.1
  simp only [e,mul_zero,zero_mul,sub_zero] at C
  unfold wt f0
  convert C using 1
  field_simp [IR_domain.1.ne'] <;> ring

theorem wt_X_IR:HasDerivAt (wt warner) (-3*g0/(1-warner^2)) x0:=by
  have A:=f_X (t:=warner) (X:=x0) (by norm_num [x0])
  unfold wt g0
  exact (A.const_mul (-3)).div_const _

theorem potT_t_IR:HasDerivAt (fun t=>potT t x0) (2*Vtt) warner:=by
  have df:DifferentiableAt ℝ (fun t=>ft t x0) warner:=by
    unfold ft F K x0
    fun_prop (disch:=first | exact IR_domain.1.ne' | exact pow_ne_zero 3 (sqrt_pos.mpr IR_domain.1).ne' | norm_num)
  have dh:DifferentiableAt ℝ htD warner:=by
    unfold htD H K
    fun_prop (disch:=first | exact IR_domain.1.ne' | exact pow_ne_zero 3 (sqrt_pos.mpr IR_domain.1).ne')
  have e:F warner x0=0:=superpotential_zero_factors.1
  have A:HasDerivAt (fun t=>F t x0*ft t x0) (f0^2) warner:=by
    have r:HasDerivAt (fun t=>F t x0) f0 warner:=f_t warner_abs (by norm_num [x0])
    have D:=r.fun_mul df.hasDerivAt
    simp only [e,zero_mul,mul_zero,zero_add,add_zero] at D
    simpa [f0,pow_two] using D
  have B:HasDerivAt (fun t=>H t*htD t) (h0^2) warner:=by
    have r:HasDerivAt H h0 warner:=h_t warner_abs
    have D:=r.fun_mul dh.hasDerivAt
    simp only [superpotential_zero_factors.2,zero_mul,mul_zero,zero_add,add_zero] at D
    simpa [h0,pow_two] using D
  have C:=IR_W_stationary.1.fun_mul wt_t_IR
  simp only [zero_mul,mul_zero,zero_add,add_zero] at C
  have C':HasDerivAt (fun t=>W t x0*wt t x0) (W warner x0*(-3*f0/(1-warner^2))) warner:=C
  unfold potT Vtt
  convert (((A.const_mul 3).fun_add (B.const_mul (4*x0/(1-x0)^2))).fun_sub (C'.const_mul 3)) using 1
  · funext t;ring
  · ring

theorem potT_X_IR:HasDerivAt (potT warner) (2*Vtx) x0:=by
  have d:DifferentiableAt ℝ (ft warner) x0:=by
    unfold ft F x0
    fun_prop (disch:=first | exact IR_domain.1.ne' | norm_num)
  have e:F warner x0=0:=superpotential_zero_factors.1
  have A:HasDerivAt (fun X=>F warner X*ft warner X) (f0*g0) x0:=by
    have r:HasDerivAt (F warner) g0 x0:=f_X (by norm_num [x0])
    have D:=r.fun_mul d.hasDerivAt
    simp only [e,zero_mul,mul_zero,zero_add,add_zero] at D
    simpa [f0,mul_comm] using D
  have C:=IR_W_stationary.2.fun_mul wt_X_IR
  simp only [zero_mul,mul_zero,zero_add,add_zero] at C
  have e':potT warner=fun X=>3*(F warner X*ft warner X)-3*(W warner X*wt warner X):=by
    funext X;unfold potT;rw [superpotential_zero_factors.2];ring
  rw [e']
  unfold Vtx
  convert (A.const_mul 3).fun_sub (C.const_mul 3) using 1
  unfold x0;ring

theorem potX_X_IR:HasDerivAt (potX warner) (2*Vxx) x0:=by
  have d:DifferentiableAt ℝ (fx warner) x0:=by
    unfold fx x0
    fun_prop (disch:=norm_num)
  have e:F warner x0=0:=superpotential_zero_factors.1
  have A:HasDerivAt (fun X=>F warner X*fx warner X) (g0^2) x0:=by
    have r:HasDerivAt (F warner) g0 x0:=f_X (by norm_num [x0])
    have D:=r.fun_mul d.hasDerivAt
    simp only [e,zero_mul,mul_zero,zero_add,add_zero] at D
    simpa [g0,pow_two] using D
  have e':potX warner=fun X=>3*(F warner X*fx warner X):=by
    funext X;unfold potX wx;rw [superpotential_zero_factors.2];ring
  rw [e']
  unfold Vxx
  convert A.const_mul 3 using 1
  ring

#print axioms potT_t_IR
#print axioms potT_X_IR
#print axioms potX_X_IR
end AdS4CFT3.MABJM
