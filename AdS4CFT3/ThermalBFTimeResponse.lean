import AdS4CFT3.ThermalBFTimeChart
import AdS4CFT3.ThermalBFDictionary

/-! The retarded transfer as a causal Fourier–Laplace integral, with exactly
one local subtraction at t=0; valid in the sharp first-QNM strip Im ω>−1. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def bfTimeNumer (k:ℝ)(w:ℂ)(t:ℝ):ℂ:=Complex.exp (I*w*(t:ℂ))*(Real.cos (k*t):ℂ)-(Real.exp (-t):ℂ)
def bfTimeKernel (k:ℝ)(w:ℂ)(t:ℝ):ℂ:=bfTimeNumer k w t/(Real.sinh t:ℂ)
lemma bfBoltzSquare (t:ℝ):Real.exp (-(2*t))=Real.exp (-t)^2:=by rw[show -(2*t)= -t+ -t by ring,Real.exp_add,pow_two]
lemma bf_time_den (t:ℝ):1-Real.exp (-(2*t))=2*Real.exp (-t)*Real.sinh t:=by
  rw[bfBoltzSquare,Real.sinh_eq,Real.exp_neg];field_simp[(Real.exp_pos t).ne'] <;> ring
lemma bf_time_phases (k:ℝ)(w:ℂ)(t:ℝ):
    Complex.exp (-aMode 0 k w*(2*(t:ℂ)))+Complex.exp (-bMode 0 k w*(2*(t:ℂ)))=
    2*(Real.exp (-t):ℂ)*Complex.exp (I*w*(t:ℂ))*(Real.cos (k*t):ℂ):=by
  let l:=I*w*(t:ℂ);let x:ℂ:=(k*t:ℝ)
  have A: -aMode 0 k w*(2*(t:ℂ))= -(t:ℂ)+l+-x*I:=by unfold aMode gaussA betaMinus horizonExp l x;push_cast;ring
  have B: -bMode 0 k w*(2*(t:ℂ))= -(t:ℂ)+l+x*I:=by unfold bMode gaussB betaMinus horizonExp l x;push_cast;ring
  have H:2*(Real.cos (k*t):ℂ)=Complex.exp (x*I)+Complex.exp (-x*I):=by rw[Complex.ofReal_cos];exact Complex.two_cos x
  rw[A,B,Complex.exp_add,Complex.exp_add (-(t:ℂ)+l),Complex.exp_add]
  rw[show ((Real.exp (-t)):ℂ)=Complex.exp (-(t:ℂ)) by push_cast;rfl]
  change _=2*Complex.exp (-(t:ℂ))*Complex.exp l*_
  linear_combination -Complex.exp (-(t:ℂ))*Complex.exp l*H
lemma bf_time_average (k:ℝ)(w:ℂ){t:ℝ}(T:0<t):
    (2:ℂ)⁻¹*(bfHalfTime (aMode 0 k w) t+bfHalfTime (bMode 0 k w) t)=bfTimeKernel k w t:=by
  let e:ℂ:=(Real.exp (-t):ℂ);let h:ℂ:=(Real.sinh t:ℂ)
  have N:e≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have P:h≠0:=Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr T).ne'
  have D:1-(Real.exp (-(2*t)):ℂ)=2*e*h:=by unfold e h;exact_mod_cast bf_time_den t
  have R:(Real.exp (-(2*t)):ℂ)=e^2:=by unfold e;exact_mod_cast bfBoltzSquare t
  let a:=Complex.exp (-aMode 0 k w*(2*(t:ℂ)));let b:=Complex.exp (-bMode 0 k w*(2*(t:ℂ)))
  let c:=Complex.exp (I*w*(t:ℂ))*(Real.cos (k*t):ℂ)
  have H:a+b=2*e*c:=by simpa only[a,b,e,c,mul_assoc] using bf_time_phases k w t
  unfold bfHalfTime;rw[D,R];change (2:ℂ)⁻¹*(2*(a-e^2)/(2*e*h)+2*(b-e^2)/(2*e*h))=(c-e)/h
  field_simp [N,P];linear_combination H
theorem saturated_retarded_time (k μ:ℝ){w:ℂ}(W: -1<w.im):
    IntegrableOn (bfTimeKernel k w) (Ioi 0) ∧
    bfScheme k w μ=(∫t in Ioi (0:ℝ),bfTimeKernel k w t)+(Real.log μ:ℂ):=by
  have H:=upper_real_parts 0 k w
  have A:=bf_time_chart_transfer (b:=aMode 0 k w) (by rw[H.1];linarith)
  have B:=bf_time_chart_transfer (b:=bMode 0 k w) (by rw[H.2];linarith)
  have I:IntegrableOn (fun t=>(2:ℂ)⁻¹*(bfHalfTime (aMode 0 k w) t+bfHalfTime (bMode 0 k w) t)) (Ioi 0):=(A.1.add B.1).const_mul _
  have Eq:EqOn (fun t=>(2:ℂ)⁻¹*(bfHalfTime (aMode 0 k w) t+bfHalfTime (bMode 0 k w) t)) (bfTimeKernel k w) (Ioi 0):=fun _ T=>bf_time_average k w T
  refine ⟨I.congr_fun Eq measurableSet_Ioi,?_⟩;rw[←setIntegral_congr_fun measurableSet_Ioi Eq,integral_const_mul,integral_add A.1 B.1,A.2,B.2,bfScheme,bfResponse,bfDatum];ring
#print axioms saturated_retarded_time
end
end AdS4CFT3.Scalar.Thermal
