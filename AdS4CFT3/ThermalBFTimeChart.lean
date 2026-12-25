import AdS4CFT3.ThermalBFDigamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A proper change of variables y=e^(2t)−1 in the already convergent
BF radial finite part. This exposes its causal time chart without
assigning separate (divergent) values to the zero-time pieces. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def bfTimeChart (t:ℝ):ℝ:=Real.exp (2*t)-1
def bfHalfTime (b:ℂ)(t:ℝ):ℂ:=2*(Complex.exp (-b*(2*(t:ℂ)))-(Real.exp (-(2*t)):ℂ))/(1-(Real.exp (-(2*t)):ℂ))
lemma bfTimeChart_image:bfTimeChart '' Ioi (0:ℝ)=Ioi 0:=by
  ext t;constructor
  · rintro ⟨u,U,rfl⟩;change 0<Real.exp (2*u)-1;apply sub_pos.mpr;exact Real.one_lt_exp_iff.mpr (mul_pos two_pos U)
  · intro T;have P:1<1+t:=by linarith [show 0<t from T]
    refine ⟨Real.log (1+t)/2,div_pos (Real.log_pos P) two_pos,?_⟩
    rw[bfTimeChart,show 2*(Real.log (1+t)/2)=Real.log (1+t) by ring,Real.exp_log (by linarith)];ring
lemma bfTimeChart_jet (t:ℝ):HasDerivAt bfTimeChart (2*Real.exp (2*t)) t:=by
  have D:=((Real.hasDerivAt_exp (2*t)).comp t ((hasDerivAt_id' t).const_mul 2)).sub_const 1
  apply D.congr_deriv;ring
lemma bfTimeChart_inj:InjOn bfTimeChart (Ioi (0:ℝ)):=by
  intro x _ y _ E;unfold bfTimeChart at E;have V:=Real.exp_injective (sub_left_inj.mp E);linarith
private lemma bf_chart_power (c:ℂ)(t:ℝ):posPower c (1+bfTimeChart t)=Complex.exp (c*(2*(t:ℂ))):=by
  rw[show 1+bfTimeChart t=Real.exp (2*t) by unfold bfTimeChart;ring,posPower,Real.log_exp];push_cast;rfl
private lemma bf_chart_alg (e x:ℂ)(N:e≠0)(M:e-1≠0):
    2*e*((x-e⁻¹)/(e-1))=2*(x-e⁻¹)/(1-e⁻¹):=by
  rw[show 1-e⁻¹=(e-1)/e by field_simp[N]]
  field_simp[N,M] <;> ring
lemma bfTimeChart_jac (b:ℂ){t:ℝ}(T:0<t):
    |2*Real.exp (2*t)| • bfDiff b (bfTimeChart t)=bfHalfTime b t:=by
  have O:1<Real.exp (2*t):=Real.one_lt_exp_iff.mpr (by linarith)
  have J:Complex.exp (-(1:ℂ)*(2*(t:ℂ)))=(Real.exp (2*t):ℂ)⁻¹:=by
    rw[neg_one_mul,Complex.exp_neg,Complex.ofReal_exp];push_cast;rfl
  have N:(Real.exp (2*t):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have M:(Real.exp (2*t):ℂ)-1≠0:=by exact_mod_cast (sub_pos.mpr O).ne'
  rw[abs_of_pos (mul_pos two_pos (Real.exp_pos _)),Complex.real_smul,bfDiff,bfNumer,bf_chart_power (-b) t,bf_chart_power (-1) t,J]
  simp only[bfTimeChart,bfHalfTime,Real.exp_neg,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact bf_chart_alg _ _ N M
lemma bf_time_chart_transfer {b:ℂ}(B:0<b.re):
    IntegrableOn (bfHalfTime b) (Ioi 0) ∧ (∫t in Ioi (0:ℝ),bfHalfTime b t)=Complex.digamma 1-Complex.digamma b:=by
  have D:∀t∈Ioi (0:ℝ),HasDerivWithinAt bfTimeChart (2*Real.exp (2*t)) (Ioi 0) t:=fun t _=>(bfTimeChart_jet t).hasDerivWithinAt
  have H:=integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi D bfTimeChart_inj (g:=bfDiff b)
  rw[bfTimeChart_image] at H
  have J:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi D bfTimeChart_inj (bfDiff b)
  rw[bfTimeChart_image] at J
  refine ⟨(H.mp (bfDiff_integrable B)).congr_fun (fun _ h=>bfTimeChart_jac b h) measurableSet_Ioi,?_⟩
  rw[←bfConstant_eq_digamma B,bfConstant,J]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t T=>(bfTimeChart_jac b T).symm)
#print axioms bf_time_chart_transfer
end
end AdS4CFT3.Scalar.Thermal
