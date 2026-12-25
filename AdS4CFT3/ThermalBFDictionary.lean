import AdS4CFT3.ThermalBFTrace

/-! BF-saturated retarded dictionary in the hyperbolic black-hole chart.
We fix unit logarithmic source with z=1/r=√u and contrast the standard
additive contact B_μ−B_1=log μ with the horizon's nonzero amplitude.
Amsel–Roberts, arXiv:1112.3964, for the BF logarithmic convention;
the finite-temperature coefficients below are derived from the actual
radial solution. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def bfProfile (k:ℝ)(ω:ℂ)(u:ℝ):ℂ:=thermalField 0 k ω u/(2*posPower ((betaMinus 0:ℝ):ℂ) u)
def bfScheme (k:ℝ)(ω:ℂ)(μ:ℝ):ℂ:=bfResponse k ω+(Real.log μ:ℂ)
lemma bf_weighted (k:ℝ)(ω:ℂ)(u:ℝ):bfProfile k ω u=stripped (horizonExp ω) (aMode 0 k ω) (bMode 0 k ω) 0 u/2:=by
  unfold bfProfile thermalField radialWeight stripped;field_simp [posPower_ne] <;> ring
lemma scaled_UV {k μ:ℝ}{ω:ℂ}(W:0≤ω.im)(M:0<μ):
    Tendsto (fun u:ℝ=>bfProfile k ω u+(Real.log (μ*Real.sqrt u):ℂ)) (𝓝[>]0) (𝓝 (bfScheme k ω μ)):=by
  have T:=upper_real_parts 0 k ω
  have A:0<(aMode 0 k ω).re:=by rw[T.1];linarith
  have B:0<(bMode 0 k ω).re:=by rw[T.2];linarith
  have Q:=((bfStripped_true_trace A B (horizonExp ω)).div_const 2).add_const (Real.log μ:ℂ)
  rw[show 2*bfDatum (aMode 0 k ω) (bMode 0 k ω)/2=bfResponse k ω by unfold bfResponse;ring] at Q
  apply Q.congr';filter_upwards [self_mem_nhdsWithin] with u U;have P:0<u:=U
  rw[bf_weighted,Real.log_mul M.ne' (Real.sqrt_pos.mpr P).ne',Real.log_sqrt P.le];push_cast;ring
lemma bf_stripped_horizon {k:ℝ}{ω:ℂ}(W:0≤ω.im):
    let v:=Complex.betaIntegral (aMode 0 k ω) (bMode 0 k ω)
    v≠0 ∧ Tendsto (fun u:ℝ=>thermalField 0 k ω u/posPower (horizonExp ω) (1-u)) (𝓝[<]1) (𝓝 v):=by
  let a:=aMode 0 k ω;let b:=bMode 0 k ω;have T:=upper_real_parts 0 k ω
  have A:0<a.re:=by unfold a;rw[T.1];linarith
  have B:0<b.re:=by unfold b;rw[T.2];linarith
  have N:Complex.betaIntegral a b≠0:=by rw[Complex.betaIntegral_eq_Gamma_mul_div _ _ A B];exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos A) (Complex.Gamma_ne_zero_of_re_pos B)) (Complex.Gamma_ne_zero_of_re_pos (by rw[Complex.add_re];linarith))
  refine ⟨N,?_⟩
  have H:Tendsto (fun u=>posPower ((betaMinus 0:ℝ):ℂ) u*eulerMode a b 0 u) (𝓝[<]1) (𝓝 (Complex.betaIntegral a b)):=by
    have J:=((posPower_deriv ((betaMinus 0:ℝ):ℂ) zero_lt_one).continuousAt.mul (bfEuler_jets A B zero_lt_one).1.continuousAt).continuousWithinAt.tendsto (s:=Iio (1:ℝ))
    simpa only[Pi.mul_def,Pi.mul_apply,posPower_at_one,euler_horizon,Complex.ofReal_zero,add_zero,one_mul] using J
  apply H.congr;intro u;unfold thermalField radialWeight;change posPower _ u*eulerMode a b 0 u=posPower _ (1-u)*posPower _ u*eulerMode a b 0 u/posPower _ (1-u);field_simp[posPower_ne]
lemma bf_scheme_shift (k:ℝ)(ω:ℂ){μ ν:ℝ}(M:0<μ)(V:0<ν):bfScheme k ω ν-bfScheme k ω μ=(Real.log (ν/μ):ℂ):=by
  rw[bfScheme,bfScheme,Real.log_div V.ne' M.ne'];push_cast;ring
lemma bf_static_origin (μ:ℝ):bfScheme 0 0 μ=((2*Real.log 2+Real.log μ:ℝ):ℂ):=by
  have A:aMode 0 0 0=1/2:=by norm_num [aMode,gaussA,horizonExp,betaMinus]
  have B:bMode 0 0 0=1/2:=by norm_num [bMode,gaussB,horizonExp,betaMinus]
  rw[bfScheme,bfResponse,bfDatum,A,B,Complex.digamma_one_half,Complex.digamma_one,←Complex.ofReal_ofNat (n:=2),←Complex.ofReal_log (by norm_num : (0:ℝ)≤2)];push_cast;ring

/-- The independent ODE, UV, IR and mass-derivative determinations refer
to the very same ingoing solution. The horizon amplitude is nonzero, and
the BF contact shift is explicit. -/
theorem saturated_thermal_dictionary {k μ:ℝ}{ω:ℂ}(W:0≤ω.im)(M:0<μ):
    (∀u∈Ioo (0:ℝ) 1, compactKG ω (-(9/4)) (angularSpec k) (thermalField 0 k ω) u=0) ∧
    Tendsto (fun u:ℝ=>bfProfile k ω u+(Real.log (μ*Real.sqrt u):ℂ)) (𝓝[>]0) (𝓝 (bfScheme k ω μ)) ∧
    (Complex.betaIntegral (aMode 0 k ω) (bMode 0 k ω)≠0 ∧ Tendsto (fun u:ℝ=>thermalField 0 k ω u/posPower (horizonExp ω) (1-u)) (𝓝[<]1) (𝓝 (Complex.betaIntegral (aMode 0 k ω) (bMode 0 k ω)))) ∧
    Tendsto (fun s:ℝ=>(green s k ω+1)/(2*(s:ℂ))) (𝓝[>]0) (𝓝 (bfResponse k ω)) :=
  ⟨fun _ U=>bf_thermal_equation W U,scaled_UV W M,bf_stripped_horizon W,bf_transfer_coalescence W⟩
#print axioms saturated_thermal_dictionary
#print axioms bf_static_origin
end
end AdS4CFT3.Scalar.Thermal
