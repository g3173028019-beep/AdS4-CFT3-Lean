import AdS4CFT3.ThermalBFDictionary

/-! Complementary scalar harmonics of a finite-area hyperbolic horizon:
λ=1/4−σ² (0≤σ≤1/2), including the spatially constant λ=0 mode. This is
not the k=0 threshold of continuous Plancherel measure on H². The same
ingoing Euler integral solves the *different* geometric radial equation,
and its forcing and response come from the real logarithmic BF trace.
Physical geometry: Belin–Maloney, arXiv:1412.0280. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

def quotientEigen (σ:ℝ):ℝ:=1/4-σ^2
def quotientA (σ:ℝ)(w:ℂ):ℂ:=horizonExp w+(1-(σ:ℂ))/2
def quotientB (σ:ℝ)(w:ℂ):ℂ:=horizonExp w+(1+(σ:ℂ))/2
def quotientBF (σ:ℝ)(w:ℂ)(u:ℝ):ℂ:=radialWeight (horizonExp w) (betaMinus 0) u*eulerMode (quotientA σ w) (quotientB σ w) 0 u
def quotientScheme (σ:ℝ)(w:ℂ)(μ:ℝ):ℂ:=bfDatum (quotientA σ w) (quotientB σ w)+(Real.log μ:ℂ)
lemma quotient_positive {σ:ℝ}(S:σ∈Icc (0:ℝ) (1/2)){w:ℂ}(W:0≤w.im):
    0<(quotientA σ w).re ∧ 0<(quotientB σ w).re:=by
  have H:(horizonExp w).re=w.im/2:=by simp [horizonExp,Complex.mul_re]
  unfold quotientA quotientB;simp [Complex.add_re,Complex.sub_re,H,Complex.div_re];constructor <;> linarith [S.1,S.2]
lemma quotient_gauss (σ:ℝ)(w:ℂ)(h:ℝ→ℂ){u:ℝ}(U:u∈Ioo 0 1)(D:∀v∈Ioo 0 1,DifferentiableAt ℝ h v)(E:DifferentiableAt ℝ (deriv h) u):
    compactKG w (-(9/4)) (quotientEigen σ) (fun v=>radialWeight (horizonExp w) (betaMinus 0) v*h v) u=
    radialWeight (horizonExp w) (betaMinus 0) u*forwardGauss (quotientA σ w) (quotientB σ w) 1 h u:=by
  let f:=fun v=>radialWeight (horizonExp w) (betaMinus 0) v*h v
  have G:=compact_gauss w 0 0 h U D E
  have Q:compactKG w (-(9/4)) (quotientEigen σ) f u=compactKG w (thermalMass 0) (angularSpec 0) f u+(σ:ℂ)^2/4*f u:=by
    unfold compactKG quotientEigen thermalMass angularSpec;push_cast;ring
  rw[Q,G];unfold f forwardGauss quotientA quotientB gaussA gaussB;norm_num [betaMinus];ring
lemma quotient_equation {σ:ℝ}(S:σ∈Icc (0:ℝ) (1/2)){w:ℂ}(W:0≤w.im){u:ℝ}(U:u∈Ioo (0:ℝ) 1):
    compactKG w (-(9/4)) (quotientEigen σ) (quotientBF σ w) u=0:=by
  obtain ⟨A,B⟩:=quotient_positive S W;unfold quotientBF;rw[quotient_gauss σ w _ U (fun v V=>(bfEuler_jets A B V.1).1.differentiableAt) (bfEuler_jets A B U.1).2.differentiableAt,bfEuler_gauss A B U.1,mul_zero]
theorem quotient_source_trace {σ μ:ℝ}(S:σ∈Icc (0:ℝ) (1/2)){w:ℂ}(W:0≤w.im)(M:0<μ):
    Tendsto (fun u:ℝ=>quotientBF σ w u/(2*posPower ((betaMinus 0:ℝ):ℂ) u)+(Real.log (μ*Real.sqrt u):ℂ)) (𝓝[>]0) (𝓝 (quotientScheme σ w μ)):=by
  obtain ⟨A,B⟩:=quotient_positive S W;have T:=((bfStripped_true_trace A B (horizonExp w)).div_const 2).add_const (Real.log μ:ℂ)
  apply (show Tendsto (fun u:ℝ=>(stripped (horizonExp w) (quotientA σ w) (quotientB σ w) 0 u+(Real.log u:ℂ))/2+(Real.log μ:ℂ)) (𝓝[>]0) (𝓝 (quotientScheme σ w μ)) by simpa [quotientScheme] using T).congr'
  filter_upwards[self_mem_nhdsWithin] with u U;have P:0<u:=U
  rw[Real.log_mul M.ne' (Real.sqrt_pos.mpr P).ne',Real.log_sqrt P.le];unfold stripped quotientBF radialWeight;push_cast;field_simp[posPower_ne] <;> ring
theorem quotient_ingoing_horizon {σ:ℝ}(S:σ∈Icc (0:ℝ) (1/2)){w:ℂ}(W:0≤w.im):
    let v:=Complex.betaIntegral (quotientA σ w) (quotientB σ w)
    v≠0 ∧ Tendsto (fun u:ℝ=>quotientBF σ w u/posPower (horizonExp w) (1-u)) (𝓝[<]1) (𝓝 v):=by
  let a:=quotientA σ w;let b:=quotientB σ w;obtain ⟨A,B⟩:=quotient_positive S W
  have N:Complex.betaIntegral a b≠0:=by rw[Complex.betaIntegral_eq_Gamma_mul_div _ _ A B];exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos A) (Complex.Gamma_ne_zero_of_re_pos B)) (Complex.Gamma_ne_zero_of_re_pos (by change 0<(a+b).re;rw[Complex.add_re];linarith))
  refine ⟨N,?_⟩
  have J:=((posPower_deriv ((betaMinus 0:ℝ):ℂ) zero_lt_one).continuousAt.mul (bfEuler_jets A B zero_lt_one).1.continuousAt).continuousWithinAt.tendsto (s:=Iio (1:ℝ))
  have H:Tendsto (fun u:ℝ=>posPower ((betaMinus 0:ℝ):ℂ) u*eulerMode a b 0 u) (𝓝[<]1) (𝓝 (Complex.betaIntegral a b)):=by simpa only[Pi.mul_def,Pi.mul_apply,posPower_at_one,euler_horizon,Complex.ofReal_zero,add_zero,one_mul,a,b] using J
  apply H.congr;intro u;unfold quotientBF radialWeight a b;field_simp[posPower_ne]
#print axioms quotient_equation
#print axioms quotient_source_trace
#print axioms quotient_ingoing_horizon
end
end AdS4CFT3.Scalar.Thermal
