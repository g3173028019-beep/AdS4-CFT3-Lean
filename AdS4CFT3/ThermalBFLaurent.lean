import AdS4CFT3.ThermalBFUnivalence
import AdS4CFT3.ThermalFrequencies

/-! The logarithmic derivative of reciprocal Gamma is used with a genuine
punctured Laurent limit. This prevents a collision of two BF pole families
from being mistaken for a second-order pole. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def bfInvGamma (z:ℂ):ℂ:=(Complex.Gamma z)⁻¹
lemma bfInvGamma_entire (z:ℂ):AnalyticAt ℂ bfInvGamma z:=(Complex.analyticOnNhd_univ_iff_differentiable.mpr Complex.differentiable_one_div_Gamma) z (mem_univ z)
lemma bfDigamma_invLog (z:ℂ):Complex.digamma z= -logDeriv bfInvGamma z:=by
  have E:(fun w:ℂ=>bfInvGamma w^(-1:ℤ))=Complex.Gamma:=by ext w;simp [bfInvGamma]
  have T:= logDeriv_fun_zpow (bfInvGamma_entire z).differentiableAt (-1)
  rw[Complex.digamma_def];simpa only[E,Int.cast_neg,Int.cast_one,neg_one_mul] using T
lemma bfDigamma_away {z:ℂ}(H:∀n:ℕ,z≠ -(n:ℂ)):AnalyticAt ℂ Complex.digamma z:=by
  have E:Complex.digamma=fun w=> -(deriv bfInvGamma w/bfInvGamma w):=funext fun w=>bfDigamma_invLog w
  rw[E];exact ((bfInvGamma_entire z).deriv.div (bfInvGamma_entire z) (inv_ne_zero (Complex.Gamma_ne_zero H))).neg
lemma bfDigamma_mero (z:ℂ):MeromorphicAt Complex.digamma z:=(Meromorphic.Gamma z).deriv.div (Meromorphic.Gamma z)
lemma bfInvGamma_lattice_jet (n:ℕ):deriv bfInvGamma (-(n:ℂ))=(gammaResidue n)⁻¹:=by
  let p:= -(n:ℂ)
  have Z:bfInvGamma p=0:=by simp [bfInvGamma,p,Complex.Gamma_neg_nat_eq_zero]
  have H:=((gamma_residue n).inv₀ (gammaResidue_ne n))
  apply tendsto_nhds_unique (bfInvGamma_entire p).differentiableAt.hasDerivAt.tendsto_slope
  apply H.congr;intro z;rw[slope_def_field,Z,sub_zero,bfInvGamma];simp only[p,sub_neg_eq_add,mul_inv,div_eq_mul_inv];ring
theorem bf_digamma_residue (n:ℕ):Tendsto (fun z:ℂ=>(z+(n:ℂ))*Complex.digamma z) (𝓝[≠] (-(n:ℂ))) (𝓝 (-1)):=by
  have Z:bfInvGamma (-(n:ℂ))=0:=by simp [bfInvGamma,Complex.Gamma_neg_nat_eq_zero]
  have N:deriv bfInvGamma (-(n:ℂ))≠0:=by rw[bfInvGamma_lattice_jet];exact inv_ne_zero (gammaResidue_ne n)
  have T:=((bfInvGamma_entire _).tendsto_mul_logDeriv_simple_zero Z N).neg
  simpa only[bfDigamma_invLog,sub_neg_eq_add,mul_neg] using T
lemma bf_affine_residue (n:ℕ)(k:ℝ):
    Tendsto (fun z:ℂ=>(z-qnm n 0 k)*Complex.digamma (aMode 0 k z)) (𝓝[≠] (qnm n 0 k)) (𝓝 (-(2*I))):=by
  let p:=qnm n 0 k;let f:=aMode 0 k
  have S:slope≠0:=div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) two_ne_zero
  have E(z:ℂ):f z+(n:ℂ)=slope*(z-p):=by simpa only[Complex.ofReal_zero,add_zero] using pole_affine n 0 k z
  have F:f p= -(n:ℂ):=by simpa only[Complex.ofReal_zero,sub_zero] using (arguments_at_qnm n 0 k).1
  have W:Tendsto f (𝓝[≠] p) (𝓝[≠] (-(n:ℂ))):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · rw[←F];exact ((bfCoords_d k p).1.continuousAt).continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z Z;change f z≠ -(n:ℂ);intro V
      have H:=E z;rw[V,neg_add_cancel] at H;exact (mul_ne_zero S (sub_ne_zero.mpr (show z≠p from Z))) H.symm
  have T:=((bf_digamma_residue n).comp W).div_const slope
  have A:(-1:ℂ)/slope= -(2*I):=by unfold slope;field_simp [Complex.I_ne_zero];linear_combination Complex.I_sq
  rw[A] at T;apply T.congr;intro z;change ((f z+(n:ℂ))*Complex.digamma (f z))/slope=(z-p)*Complex.digamma (f z);rw[E];field_simp[S]
lemma bfScheme_meromorphic (k μ:ℝ):Meromorphic (fun z=>bfScheme k z μ):=by
  intro z
  have A:AnalyticAt ℂ (aMode 0 k) z:=by unfold aMode gaussA horizonExp;fun_prop
  have B:AnalyticAt ℂ (bMode 0 k) z:=by unfold bMode gaussB horizonExp;fun_prop
  exact ((MeromorphicAt.const (Complex.digamma 1) z).sub (((bfDigamma_mero _).comp_analyticAt A).add ((bfDigamma_mero _).comp_analyticAt B) |>.div (MeromorphicAt.const (2:ℂ) z))).add (MeromorphicAt.const (Real.log μ:ℂ) z)
lemma bfScheme_off {k μ:ℝ}{z:ℂ}(A:∀n:ℕ,z≠qnm n 0 k)(B:∀n:ℕ,z≠qnm n 0 (-k)):AnalyticAt ℂ (fun w=>bfScheme k w μ) z:=by
  have X:AnalyticAt ℂ (aMode 0 k) z:=by unfold aMode gaussA horizonExp;fun_prop
  have Y:AnalyticAt ℂ (bMode 0 k) z:=by unfold bMode gaussB horizonExp;fun_prop
  have C:∀n:ℕ,aMode 0 k z≠ -(n:ℂ):=fun n E=>A n ((arg_eq_negNat_iff n 0 k z).mp (by simpa only[Complex.ofReal_zero,add_zero] using E))
  have D:∀n:ℕ,bMode 0 k z≠ -(n:ℂ):=fun n E=>B n ((arg_eq_negNat_iff n 0 (-k) z).mp (by simpa only[Complex.ofReal_zero,add_zero,symmetric_b] using E))
  exact (analyticAt_const.sub ((((bfDigamma_away C).comp (x:=z) X).add ((bfDigamma_away D).comp (x:=z) Y)).div analyticAt_const (by norm_num))).add analyticAt_const
#print axioms bf_affine_residue
end
end AdS4CFT3.Scalar.Thermal
