import AdS4CFT3.ThermalConeDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The time-tip distribution in standard conformal quantization. Its
divergent contact and finite remaining normalized measure follow from true
positive-time integrals, not from assigning δ(0) a value. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def tipPoisson (σ t:ℝ):ℝ:=Real.sin σ/(Real.cosh t+Real.cos σ)
def tipOrigin (σ t:ℝ):ℝ:=cauchyWindow (coneCenter t σ) (coneWidth t σ) 1
lemma halfangle_pos {σ:ℝ}(h:σ∈Ioo 0 Real.pi):0<Real.cos (σ/2) ∧ 0<Real.sin (σ/2):=by
  constructor
  · apply Real.cos_pos_of_mem_Ioo;constructor <;> linarith [h.1,h.2,Real.pi_pos]
  · apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [h.1,h.2,Real.pi_pos]
lemma tip_den_pos {σ:ℝ}(h:σ∈Ioo 0 Real.pi)(t:ℝ):0<Real.cosh t+Real.cos σ:=by
  have C:-1<Real.cos σ:=by simpa only[Real.cos_pi] using (Real.cos_lt_cos_of_nonneg_of_le_pi h.1.le (le_refl Real.pi) h.2)
  linarith [Real.one_le_cosh t]
lemma tip_formula (σ t:ℝ):tipOrigin σ t=Real.sin σ*Real.sinh t/(Real.cosh t+Real.cos σ)^2:=by
  have S:Real.sinh t^2=Real.cosh t^2-1:=by linarith [Real.cosh_sq_sub_sinh_sq t]
  have C:Real.sin σ^2=1-Real.cos σ^2:=by linarith [Real.sin_sq_add_cos_sq σ]
  unfold tipOrigin cauchyWindow coneCenter coneWidth;rw[mul_comm (Real.sinh t) (Real.sin σ)];congr 1;rw[mul_pow,C,S];ring
lemma tipPoisson_deriv {σ:ℝ}(h:σ∈Ioo 0 Real.pi)(t:ℝ):HasDerivAt (tipPoisson σ) (-tipOrigin σ t) t:=by
  have D:HasDerivAt (fun x:ℝ=>Real.cosh x+Real.cos σ) (Real.sinh t) t:=(Real.hasDerivAt_cosh t).add_const _
  apply ((hasDerivAt_const t (Real.sin σ)).div D (tip_den_pos h t).ne').congr_deriv;rw[tip_formula];ring
lemma tipPoisson_at_zero {σ:ℝ}(h:σ∈Ioo 0 Real.pi):tipPoisson σ 0=Real.tan (σ/2):=by
  have R:σ=2*(σ/2):=by ring
  have S:Real.sin σ=2*Real.sin (σ/2)*Real.cos (σ/2):=by nth_rw 1[R];rw[Real.sin_two_mul]
  have C:Real.cos σ=2*(Real.cos (σ/2))^2-1:=by nth_rw 1[R];rw[Real.cos_two_mul]
  rw[tipPoisson,Real.cosh_zero,S,C,Real.tan_eq_sin_div_cos];field_simp[(halfangle_pos h).1.ne'] <;> ring
lemma tipPoisson_nonneg {σ:ℝ}(h:σ∈Ioo 0 Real.pi)(t:ℝ):0≤tipPoisson σ t:=(div_pos (Real.sin_pos_of_pos_of_lt_pi h.1 h.2) (tip_den_pos h t)).le
lemma tipOrigin_nonneg {σ:ℝ}(h:σ∈Ioo 0 Real.pi){t:ℝ}(ht:0≤t):0≤tipOrigin σ t:=by
  rw[tip_formula];exact div_nonneg (mul_nonneg (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).le (Real.sinh_nonneg_iff.mpr ht)) (sq_nonneg _)
lemma tipPoisson_top (σ:ℝ):Tendsto (tipPoisson σ) atTop (𝓝 0):=by
  have C:Tendsto Real.cosh atTop atTop:=by
    apply tendsto_atTop_mono (f:=fun t:ℝ=>Real.exp t/2) _ (Real.tendsto_exp_atTop.atTop_div_const (by norm_num:0<(2:ℝ)))
    intro t;rw[Real.cosh_eq];linarith[Real.exp_pos (-t)]
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ C)

lemma tip_origin_mass {σ:ℝ}(h:σ∈Ioo 0 Real.pi):
    IntegrableOn (tipOrigin σ) (Ioi 0) ∧ (∫t in Ioi (0:ℝ),tipOrigin σ t)=Real.tan (σ/2):=by
  have D(t:ℝ):HasDerivAt (fun x=> -tipPoisson σ x) (tipOrigin σ t) t:=by change HasDerivAt (-tipPoisson σ) _ _;exact (tipPoisson_deriv h t).neg.congr_deriv (neg_neg _)
  have T:Tendsto (fun t=> -tipPoisson σ t) atTop (𝓝 0):=by simpa only[neg_zero] using (tipPoisson_top σ).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (a:=0) (fun t _=>D t) (fun t ht=>tipOrigin_nonneg h (le_of_lt ht)) T,?_⟩
  rw[integral_Ioi_of_hasDerivAt_of_nonneg' (a:=0) (fun t _=>D t) (fun t ht=>tipOrigin_nonneg h (le_of_lt ht)) T,tipPoisson_at_zero h];ring

def halfSpeed (t:ℝ):ℝ:=Real.sinh (t/2)/Real.cosh (t/2)
set_option maxHeartbeats 450000 in
lemma halfSpeed_deriv (t:ℝ):HasDerivAt halfSpeed (1/(2*(Real.cosh (t/2))^2)) t:=by
  have D:HasDerivAt (fun x:ℝ=>x/2) (1/2) t:=(hasDerivAt_id t).div_const 2
  have A:HasDerivAt (fun x:ℝ=>Real.sinh (x/2)) (Real.cosh (t/2)*(1/2)) t:=HasDerivAt.comp (h₂:=Real.sinh) (h:=fun x:ℝ=>x/2) t (Real.hasDerivAt_sinh (t/2)) D
  have B:HasDerivAt (fun x:ℝ=>Real.cosh (x/2)) (Real.sinh (t/2)*(1/2)) t:=HasDerivAt.comp (h₂:=Real.cosh) (h:=fun x:ℝ=>x/2) t (Real.hasDerivAt_cosh (t/2)) D
  unfold halfSpeed;apply (A.div B (Real.cosh_pos _).ne').congr_deriv
  field_simp[(Real.cosh_pos (t/2)).ne'];linear_combination Real.cosh_sq_sub_sinh_sq (t/2)
lemma halfSpeed_zero :halfSpeed 0=0:=by simp [halfSpeed]
lemma halfSpeed_top :Tendsto halfSpeed atTop (𝓝 1):=by
  have A:Tendsto (fun t:ℝ=>Real.exp (-(t/2))) atTop (𝓝 0):=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num:0<(2:ℝ))))
  have B:Tendsto (fun t:ℝ=>Real.exp (-(t/2))/Real.cosh (t/2)) atTop (𝓝 0):=by
    apply squeeze_zero (fun t=>div_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) _ A
    intro t;exact div_le_self (Real.exp_pos _).le (Real.one_le_cosh _)
  have E(t:ℝ):halfSpeed t=1-Real.exp (-(t/2))/Real.cosh (t/2):=by
    unfold halfSpeed;field_simp[(Real.cosh_pos (t/2)).ne'];rw[Real.sinh_eq,Real.cosh_eq];ring
  simpa only[sub_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).sub B).congr (fun t=>(E t).symm)

lemma halfDen {σ:ℝ}(h:σ∈Ioo 0 Real.pi)(t:ℝ):
    tipPoisson σ t = Real.tan (σ/2)/((Real.cosh (t/2))^2+(Real.tan (σ/2))^2*(Real.sinh (t/2))^2):=by
  let c:=Real.cos (σ/2);let s:=Real.sin (σ/2);let a:=Real.cosh (t/2);let b:=Real.sinh (t/2)
  have cp:0<c:=(halfangle_pos h).1;have ap:0<a:=Real.cosh_pos _
  have rs:s^2=1-c^2:=by unfold s c;linarith [Real.sin_sq_add_cos_sq (σ/2)]
  have ab:a^2=1+b^2:=by unfold a b;linarith [Real.cosh_sq_sub_sinh_sq (t/2)]
  have S:Real.sin σ=2*s*c:=by calc _=Real.sin (2*(σ/2)):=by congr 1;ring
                                  _=_:=Real.sin_two_mul _
  have C:Real.cos σ=2*c^2-1:=by calc _=Real.cos (2*(σ/2)):=by congr 1;ring
                                  _=_:=Real.cos_two_mul _
  have T:Real.cosh t=a^2+b^2:=by calc _=Real.cosh (t/2+t/2):=by congr 1;ring
                                     _=_:=by rw[Real.cosh_add];unfold a b;ring
  rw[tipPoisson,S,C,T,Real.tan_eq_sin_div_cos];change 2*s*c/(a^2+b^2+(2*c^2-1))=(s/c)/(a^2+(s/c)^2*b^2)
  have F:0<a^2+(s/c)^2*b^2:=add_pos_of_pos_of_nonneg (sq_pos_of_pos ap) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have L:0<a^2+b^2+(2*c^2-1):=by linarith [sq_pos_of_pos cp,sq_nonneg b]
  apply (div_eq_div_iff L.ne' F.ne').mpr;field_simp [cp.ne'];rw[rs,ab];ring

def tipPrimitive (σ t:ℝ):ℝ:=2*Real.arctan (Real.tan (σ/2)*halfSpeed t)
lemma tipPrimitive_deriv {σ:ℝ}(h:σ∈Ioo 0 Real.pi)(t:ℝ):HasDerivAt (tipPrimitive σ) (tipPoisson σ t) t:=by
  have D:=((Real.hasDerivAt_arctan _).comp t ((halfSpeed_deriv t).const_mul (Real.tan (σ/2)))).const_mul 2
  apply D.congr_deriv;rw[halfDen h];unfold halfSpeed;field_simp [(Real.cosh_pos (t/2)).ne',show (0:ℝ)<1+(Real.tan (σ/2)*(Real.sinh (t/2)/Real.cosh (t/2)))^2 by positivity] <;> ring

theorem tip_poisson_mass {σ:ℝ}(h:σ∈Ioo 0 Real.pi):
    IntegrableOn (tipPoisson σ) (Ioi 0) ∧ (∫t in Ioi (0:ℝ),tipPoisson σ t)=σ:=by
  have T:Tendsto (tipPrimitive σ) atTop (𝓝 σ):=by
    have L:=(Real.continuous_arctan.continuousAt.tendsto.comp (halfSpeed_top.const_mul (Real.tan (σ/2)))).const_mul 2
    have J:Real.arctan (Real.tan (σ/2))=σ/2:=Real.arctan_tan (by linarith [h.1,Real.pi_pos]) (by linarith [h.2])
    change Tendsto (tipPrimitive σ) atTop (𝓝 (2*Real.arctan (Real.tan (σ/2)*1))) at L
    rw[mul_one,J,show 2*(σ/2)=σ by ring] at L;exact L
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun t _=>tipPrimitive_deriv h t) (fun t _=>tipPoisson_nonneg h t) T,?_⟩
  rw[integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _=>tipPrimitive_deriv h t) (fun t _=>tipPoisson_nonneg h t) T];simp [tipPrimitive,halfSpeed_zero]

#print axioms tip_origin_mass
#print axioms tip_poisson_mass
end
end AdS4CFT3.Scalar.Thermal
