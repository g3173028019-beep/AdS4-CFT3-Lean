import AdS4CFT3.ThermalRobinSector

/-! Pole-free thermal Robin boundary conditions in the entire BF window.
Convention: B=κA with A slow, B fast, and exp(−iωt) time dependence;
positive imaginary frequency is growing. Compare de Souza Campos–Dappiaggi,
arXiv:2011.03812, §IV.B, in their boundary-angle convention. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def mixedPref (s:ℝ):ℝ:=Real.Gamma (-s)/Real.Gamma s
def abscissa (s γ:ℝ):ℝ:=(1-s+γ)/2
def criticalRobin (s:ℝ):ℝ:=mixedPref s*(ratioR s (abscissa s 0))^2
def robinDen (s κ xi:ℝ)(ω:ℂ):ℂ:=responseDatum (aMode s xi ω) (bMode s xi ω) s-(κ:ℂ)*sourceDatum (aMode s xi ω) (bMode s xi ω) s
def mixedThermalGreen (s κ xi:ℝ)(ω:ℂ):ℂ:=((κ:ℂ)-green s xi ω)⁻¹
lemma mixedPref_neg {s:ℝ}(S:0<s)(U:s<1):mixedPref s<0:=by
  have P:=Real.Gamma_pos_of_pos (show 0< -s+1 by linarith)
  rw[Real.Gamma_add_one (neg_ne_zero.mpr S.ne')] at P
  exact div_neg_of_neg_of_pos (neg_of_mul_pos_right P (neg_nonpos.mpr S.le)) (Real.Gamma_pos_of_pos S)
lemma critical_neg {s:ℝ}(S:0<s)(U:s<1):criticalRobin s<0:=mul_neg_of_neg_of_pos (mixedPref_neg S U) (sq_pos_of_pos (ratioR_pos S (by unfold abscissa;linarith)))
lemma green_product (s xi:ℝ)(ω:ℂ):green s xi ω=(mixedPref s:ℂ)*(ratioC s (aMode s xi ω)*ratioC s (bMode s xi ω)):=by
  have P:(mixedPref s:ℂ)=Complex.Gamma (-(s:ℂ))/Complex.Gamma (s:ℂ):=by rw[mixedPref,Complex.ofReal_div,←Complex.Gamma_ofReal,←Complex.Gamma_ofReal,Complex.ofReal_neg]
  rw[P];unfold green ratioC;simp only[div_eq_mul_inv,mul_inv];ring
lemma robinDen_zero_iff {s κ xi:ℝ}{ω:ℂ}(S:0<s)(U:s<1)(W:0<ω.im):robinDen s κ xi ω=0 ↔ green s xi ω=(κ:ℂ):=by
  have B:0<(bMode s xi ω).re:=by rw[(upper_real_parts _ _ _).2];linarith
  have N:=sourceDatum_ne (a:=aMode s xi ω) B S
  rw[robinDen,sub_eq_zero,←upper_response_ratio S U W,div_eq_iff N]

lemma green_mod_gap {s:ℝ}(S:0<s)(U:s<1)(xi:ℝ){ω:ℂ}(W:0<ω.im):
    -criticalRobin s<‖green s xi ω‖:=by
  let x:=abscissa s ω.im;let x0:=abscissa s 0
  have X0:0<x0:=by unfold x0 abscissa;linarith
  have V:x0<x:=by unfold x x0 abscissa;linarith
  have A:(aMode s xi ω).re=x:=(upper_real_parts _ _ _).1
  have B:(bMode s xi ω).re=x:=(upper_real_parts _ _ _).2
  have RA:=ratioC_mod (z:=aMode s xi ω) (by rw[A];exact X0.trans V) S
  have RB:=ratioC_mod (z:=bMode s xi ω) (by rw[B];exact X0.trans V) S;rw[A] at RA;rw[B] at RB
  have R:=ratioR_mono S X0 V
  have K:(ratioR s x0)^2<‖ratioC s (aMode s xi ω)‖*‖ratioC s (bMode s xi ω)‖:=by
    calc _<(ratioR s x)^2:=sq_lt_sq₀ (ratioR_pos S X0).le (ratioR_pos S (X0.trans V)).le |>.mpr R
         _≤_:=by rw[pow_two];exact mul_le_mul RA RB (ratioR_pos S (X0.trans V)).le (norm_nonneg _)
  rw[criticalRobin,green_product,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (mixedPref_neg S U),←neg_mul]
  exact mul_lt_mul_of_pos_left K (neg_pos.mpr (mixedPref_neg S U))
lemma right_product_not_nonpos {a b:ℂ}(A:0<a.re)(B:0<b.re){v:ℝ}(V:v≤0):a*b≠(v:ℂ):=by
  intro E;have L:b=(v:ℂ)/a:=(eq_div_iff (re_pos_ne A)).mpr (by rw[mul_comm b a];exact E)
  rw[L,Complex.div_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero] at B
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg V A.le) (Complex.normSq_nonneg a))) B
lemma green_not_nonneg {s κ:ℝ}(S:0<s)(U:s<1)(K:0≤κ)(xi:ℝ){ω:ℂ}(W:0<ω.im):green s xi ω≠(κ:ℂ):=by
  have X:0<(aMode s xi ω).re:=by rw[(upper_real_parts _ _ _).1];linarith
  have Y:0<(bMode s xi ω).re:=by rw[(upper_real_parts _ _ _).2];linarith
  have C:=mixedPref_neg S U;intro E;rw[green_product] at E
  apply right_product_not_nonpos (ratio_right X S U.le) (ratio_right Y S U.le) (div_nonpos_of_nonneg_of_nonpos K C.le)
  rw[Complex.ofReal_div];apply (eq_div_iff (Complex.ofReal_ne_zero.mpr C.ne)).mpr;simpa only[mul_comm (mixedPref s:ℂ)] using E

/-- No growing ingoing mode, for every H² spectral parameter and every
complex upper-half-plane frequency, including off-axis frequencies. -/
theorem robin_stable {s κ:ℝ}(S:0<s)(U:s<1)(K:criticalRobin s≤κ)(xi:ℝ){ω:ℂ}(W:0<ω.im):robinDen s κ xi ω≠0:=by
  intro E;have G:green s xi ω=(κ:ℂ):=(robinDen_zero_iff S U W).mp E
  by_cases H:0≤κ
  · exact green_not_nonneg S U H xi W G
  · have Q:=green_mod_gap S U xi W;rw[G,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (lt_of_not_ge H)] at Q;linarith
lemma green_UHP {s:ℝ}(S:0<s)(xi:ℝ){ω:ℂ}(W:0<ω.im):AnalyticAt ℂ (green s xi) ω:=by
  have H(k:ℝ)(n:ℕ):ω≠qnm n s k:=by
    intro E;have J:=congrArg Complex.im E
    simp [qnm,Complex.mul_im,Complex.mul_re] at J;linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact green_analytic_off (H xi) (H (-xi))
theorem mixedGreen_holomorphic {s κ:ℝ}(S:0<s)(U:s<1)(K:criticalRobin s≤κ)(xi:ℝ){ω:ℂ}(W:0<ω.im):
    AnalyticAt ℂ (mixedThermalGreen s κ xi) ω:=by
  have N:green s xi ω≠(κ:ℂ):=fun E=>robin_stable S U K xi W ((robinDen_zero_iff S U W).mpr E)
  exact (analyticAt_const.sub (green_UHP S xi W)).inv (sub_ne_zero.mpr N.symm)

#print axioms robin_stable
#print axioms mixedGreen_holomorphic
end
end AdS4CFT3.Scalar.Thermal
