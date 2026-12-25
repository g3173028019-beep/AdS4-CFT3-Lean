import AdS4CFT3.ThermalBFDictionary
import AdS4CFT3.ThermalRobinBand
import Mathlib.Analysis.Calculus.Deriv.Star

/-! The saturated-BF Euclidean coefficient, including its genuine
imaginary-frequency and momentum monotonicity and the unit digamma shift. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter
open scoped Topology ComplexConjugate
noncomputable section

def bfZ (k g:ℝ):ℂ:=vertical ((1+g)/2) (k/2)
def bfEuclid (k g:ℝ):ℝ:=(Complex.digamma 1).re-(Complex.digamma (bfZ k g)).re
def bfStride (k g:ℝ):ℝ:=2*(1+g)/((1+g)^2+k^2)
lemma dg_conj (z:ℂ):Complex.digamma (conj z)=conj (Complex.digamma z):=by
  have F:conj ∘ Complex.Gamma ∘ conj=Complex.Gamma:=by ext w;simp [Complex.Gamma_conj]
  have K:=congrFun (deriv_conj_conj (f:=Complex.Gamma)) (conj z)
  rw[F] at K;simp only[Function.comp_apply,Complex.conj_conj] at K
  rw[Complex.digamma_def,logDeriv_apply,logDeriv_apply,K,Complex.Gamma_conj,map_div₀]
lemma bf_imag_coords (k g:ℝ):aMode 0 k (imaginaryMode g)=bfZ k g ∧ bMode 0 k (imaginaryMode g)=conj (bfZ k g):=by
  unfold bfZ vertical aMode bMode gaussA gaussB imaginaryMode horizonExp betaMinus;push_cast
  simp only[map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,map_div₀,map_ofNat,map_one,map_zero]
  constructor <;> linear_combination -(g:ℂ)/2*Complex.I_sq
lemma bf_imaginary (k g:ℝ):bfResponse k (imaginaryMode g)=(bfEuclid k g:ℂ):=by
  rw[bfResponse,bfDatum,(bf_imag_coords k g).1,(bf_imag_coords k g).2,dg_conj,bfEuclid,Complex.digamma_one]
  apply Complex.ext <;> simp [Complex.div_re,Complex.div_im] <;> ring
lemma bfEuclid_mass (k:ℝ){g:ℝ}(G:0≤g):
    Tendsto (fun s:ℝ=>(euclidRobin s k g+1)/(2*s)) (𝓝[>]0) (𝓝 (bfEuclid k g)):=by
  have H:=bf_transfer_coalescence (k:=k) (ω:=imaginaryMode g) (by rwa[imaginary_im])
  have T:=Complex.continuous_re.continuousAt.tendsto.comp H;rw[bf_imaginary,Complex.ofReal_re] at T
  apply T.congr;intro s;change ((green s k (imaginaryMode g)+1)/(2*(s:ℂ))).re=_
  rw[euclid_product,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_re]
lemma bf_time_anti (k:ℝ):AntitoneOn (bfEuclid k) (Ici 0):=by
  intro x X y Y H;apply le_of_tendsto_of_tendsto (bfEuclid_mass k Y) (bfEuclid_mass k X)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with s S
  exact div_le_div_of_nonneg_right (add_le_add_left ((mode_euclid_strict S.1 S.2 k).antitoneOn X Y H) _) (by linarith [S.1])
lemma bf_space_anti {g:ℝ}(G:0≤g):AntitoneOn (fun k=>bfEuclid k g) (Ici 0):=by
  intro x X y Y H;apply le_of_tendsto_of_tendsto (bfEuclid_mass y G) (bfEuclid_mass x G)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one:(0:ℝ)<1)] with s S
  exact div_le_div_of_nonneg_right (add_le_add_left ((momentum_strict S.1 S.2 G).antitoneOn X Y H) _) (by linarith [S.1])
lemma bfZ_shift (k g:ℝ):bfZ k (g+2)=bfZ k g+1:=by unfold bfZ vertical;push_cast;ring
lemma bfZ_re (k g:ℝ):(bfZ k g).re=(1+g)/2:=vertical_re _ _
lemma bfZ_im (k g:ℝ):(bfZ k g).im=k/2:=vertical_im _ _
lemma bfZ_inv (k g:ℝ):(bfZ k g)⁻¹.re=bfStride k g:=by
  rw[Complex.inv_re,Complex.normSq_apply,bfZ_re,bfZ_im,bfStride]
  rw[show (1+g)/2*((1+g)/2)+(k/2)*(k/2)=((1+g)^2+k^2)/4 by ring, div_div_eq_mul_div];ring
lemma bfEuclid_shift (k:ℝ){g:ℝ}(G:0≤g):bfEuclid k g=bfEuclid k (g+2)+bfStride k g:=by
  have X:0<(bfZ k g).re:=by rw[bfZ_re];linarith
  rw[bfEuclid,bfEuclid,bfZ_shift,Complex.digamma_apply_add_one _ (right_nat_avoid X),Complex.add_re,←bfZ_inv];ring
lemma bfStride_pos (k:ℝ){g:ℝ}(G:0≤g):0<bfStride k g:=by
  have X:0<1+g:=by linarith
  exact div_pos (mul_pos two_pos X) (add_pos_of_pos_of_nonneg (sq_pos_of_pos X) (sq_nonneg _))
lemma bf_stride_strict {g:ℝ}(G:0≤g):StrictAntiOn (fun k=>bfStride k g) (Ici 0):=by
  intro x X y Y H
  have A:0<1+g:=by linarith
  exact div_lt_div_of_pos_left (mul_pos two_pos A) (add_pos_of_pos_of_nonneg (sq_pos_of_pos A) (sq_nonneg _)) (by linarith [(sq_lt_sq₀ (show 0≤x from X) (show 0≤y from Y)).mpr H])
theorem bf_space_strict {g:ℝ}(G:0≤g):StrictAntiOn (fun k=>bfEuclid k g) (Ici 0):=by
  intro x X y Y H
  change bfEuclid y g<bfEuclid x g;rw[bfEuclid_shift y G,bfEuclid_shift x G]
  exact add_lt_add_of_le_of_lt (bf_space_anti (by linarith : 0≤g+2) X Y H.le) (bf_stride_strict G X Y H)
#print axioms bf_space_strict
end
end AdS4CFT3.Scalar.Thermal
