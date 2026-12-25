import AdS4CFT3.ThermalBFApery
import AdS4CFT3.ThermalBFMonotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Half-argument thermal derivatives are extracted independently from the
coalescing Gamma data. ζ(3) is identified with mathlib's Riemann zeta, not
an unevaluated second derivative of the thermal response. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def halfSplit (f:ℂ→ℂ)(s:ℝ):ℝ:=(f (1/2+(s:ℂ)/2)-f (1/2-(s:ℂ)/2)).re
lemma halfSplit_jet {f:ℂ→ℂ}(D:DifferentiableAt ℂ f (1/2)):
    HasDerivAt (halfSplit f) (deriv f (1/2)).re 0:=by
  have J:HasDerivAt (fun z:ℂ=>z/2) (1/2:ℂ) 0:=(hasDerivAt_id' 0).div_const (2:ℂ)
  have P:=D.hasDerivAt.comp_of_eq (0:ℂ) (J.const_add (1/2:ℂ)) (by norm_num)
  have M:=D.hasDerivAt.comp_of_eq (0:ℂ) ((hasDerivAt_const (0:ℂ) (1/2:ℂ)).sub J) (by norm_num)
  have T:=(P.sub M).real_of_complex (z:=0)
  apply T.congr_deriv;congr 1;ring
lemma slope_div_right {f:ℝ→ℝ}{d:ℝ}(D:HasDerivAt f d 0)(Z:f 0=0):
    Tendsto (fun x=>f x/x) (𝓝[>]0) (𝓝 d):=by
  apply (hasDerivAt_iff_tendsto_slope_left_right.mp D).2.congr;intro s
  rw[_root_.slope,sub_zero,vsub_eq_sub,Z,sub_zero,smul_eq_mul,div_eq_inv_mul]
lemma halfSplit_limit {f:ℂ→ℂ}(D:DifferentiableAt ℂ f (1/2)):
    Tendsto (fun s=>halfSplit f s/s) (𝓝[>]0) (𝓝 (deriv f (1/2)).re):=
  slope_div_right (halfSplit_jet D) (by simp [halfSplit])
lemma psi_as_split (s:ℝ):psiGap s=halfSplit Complex.digamma s:=by
  have E:gammaAnchor s 0=(1/2:ℂ)-(s:ℂ)/2:=by unfold gammaAnchor abscissa;push_cast;ring
  rw[psiGap,halfSplit,E,show (1/2:ℂ)-(s:ℂ)/2+(s:ℂ)=1/2+(s:ℂ)/2 by ring]
lemma tri_as_split (s:ℝ):triGap s= -halfSplit (deriv Complex.digamma) s:=by
  have E:gammaAnchor s 0=(1/2:ℂ)-(s:ℂ)/2:=by unfold gammaAnchor abscissa;push_cast;ring
  rw[triGap,halfSplit,E,show (1/2:ℂ)-(s:ℂ)/2+(s:ℂ)=1/2+(s:ℂ)/2 by ring,Complex.sub_re,Complex.sub_re];ring
lemma bf_psiGap_limit:Tendsto (fun s:ℝ=>psiGap s/s) (𝓝[>]0) (𝓝 (Real.pi^2/2)):=by
  let h:=fun s:ℝ=>Real.pi*Real.tan (Real.pi*s/2)
  have P:=((hasDerivAt_id' (0:ℝ)).const_mul Real.pi).div_const 2
  have D:=((Real.hasDerivAt_tan (x:=0) (by norm_num)).comp_of_eq 0 P (by norm_num)).const_mul Real.pi
  have J:HasDerivAt h (Real.pi^2/2) 0:=by apply D.congr_deriv;norm_num <;> ring
  apply (slope_div_right J (by simp[h])).congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with s S;rw[psi_reflection S.1 S.2]

lemma trigamma_half_re : (deriv Complex.digamma (1/2)).re=Real.pi^2/2:=by
  have H:=halfSplit_limit (dg_analytic (z:=(1/2:ℂ)) (by norm_num)).differentiableAt
  apply tendsto_nhds_unique H;simpa only[psi_as_split] using bf_psiGap_limit
lemma tetragamma_half_re : (deriv (deriv Complex.digamma) (1/2)).re= -14*aperyZ:=by
  have H:=halfSplit_limit (dg_analytic (z:=(1/2:ℂ)) (by norm_num)).deriv.differentiableAt
  have T:=bf_triGap_limit.neg;apply tendsto_nhds_unique H
  simpa only[tri_as_split,neg_div,neg_neg,neg_mul] using T
lemma trigamma_conj (z:ℂ):deriv Complex.digamma (conj z)=conj (deriv Complex.digamma z):=by
  have F:conj ∘ Complex.digamma ∘ conj=Complex.digamma:=by ext w;simp [dg_conj]
  have K:=congrFun (deriv_conj_conj (f:=Complex.digamma)) (conj z)
  rw[F] at K;simpa only[Function.comp_apply,Complex.conj_conj] using K
lemma trigamma_half:deriv Complex.digamma (1/2)=((Real.pi^2/2:ℝ):ℂ):=by
  have J:=congrArg Complex.im (trigamma_conj (1/2));norm_num only[map_div₀,map_one,map_ofNat,Complex.conj_im] at J
  apply Complex.ext;exact trigamma_half_re;rw[Complex.ofReal_im];linarith
def bfRelaxD:ℝ:=7*aperyZ/Real.pi^2
lemma bfRelaxD_pos:0<bfRelaxD:=by unfold bfRelaxD;positivity [aperyZ_pos,Real.pi_pos]
/-- Noncommuting pole/source normalizations cancel in the relaxation ratio:
the exact open-BF-window relaxation coefficient has this finite limit. -/
theorem mass_relaxation_to_BF:Tendsto relaxD (𝓝[>]0) (𝓝 bfRelaxD):=by
  have T:=bf_triGap_limit.div (bf_psiGap_limit.const_mul 4) (by positivity [Real.pi_pos])
  have E:14*aperyZ/(4*(Real.pi^2/2))=bfRelaxD:=by unfold bfRelaxD;ring
  rw[E] at T;apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with s S
  change (triGap s/s)/(4*(psiGap s/s))=relaxD s;rw[relaxation_polygamma S.1 S.2]
  rw[←mul_div_assoc,div_div_div_cancel_right₀ S.1.ne']
#print axioms mass_relaxation_to_BF
end
end AdS4CFT3.Scalar.Thermal
