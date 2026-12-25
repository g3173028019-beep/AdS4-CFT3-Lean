import AdS4CFT3.HydroElectricRNFiniteKIRPositive
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-!
# Exact positive Euclidean/real-Laplace throat canonical momentum

For s>0, the true generic regular wave decays at the future
horizon and its canonical momentum has zero horizon limit.
The actual positive field then yields J′=(s²/F₂+6 δ(δ−1))ψ>0
for δ≥1. The result is a positive real canonical impedance on
every exterior throat radius, not a positivity assumption on a
global AdS₄ matching constant.
-/
noncomputable section
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom

lemma amp_real_rpow {d μ x:ℝ} (X:x∈Ioo 0 1):
    amp d (μ:ℂ) x=((x^(μ/2))*((1-x)^d):ℝ):=by
  unfold amp
  rw [Real.rpow_def_of_pos X.1,Real.rpow_def_of_pos (sub_pos.mpr X.2),←Real.exp_add,ofReal_exp]
  congr 1;push_cast;ring

lemma amp_tip_decay {d μ:ℝ} (M:0<μ):
    Tendsto (amp d (μ:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have p:0<μ/2:=by positivity
  have A:ContinuousAt (fun x:ℝ=>x^(μ/2)) 0:=Real.continuousAt_rpow_const 0 (μ/2) (Or.inr p.le)
  have a:Tendsto (fun x:ℝ=>x^(μ/2)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa [Real.zero_rpow p.ne'] using A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have C:ContinuousAt (fun x:ℝ=>(1-x)^d) 0:=
    (show ContinuousAt (fun x:ℝ=>1-x) 0 by fun_prop).rpow_const (Or.inl (by norm_num))
  have c:Tendsto (fun x:ℝ=>(1-x)^d) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have q:Tendsto (fun x:ℝ=>((x^(μ/2)*(1-x)^d:ℝ):ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (a.mul c)
  apply q.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  exact (amp_real_rpow X).symm

lemma tipCoord_tip {κ:ℝ} (K:0<κ):
    Tendsto (tipCoord κ) (𝓝[>](0:ℝ)) (𝓝[>](0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h:ContinuousAt (tipCoord κ) 0:=by
      unfold tipCoord
      exact (show ContinuousAt (fun x:ℝ=>6*x) 0 by fun_prop).div
        (show ContinuousAt (fun x:ℝ=>κ+6*x) 0 by fun_prop) (show κ+6*0≠0 by simpa using K.ne')
    simpa [tipCoord] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with R (R0:0<R)
    exact (tipCoord_range K R0).1

theorem local_momentum_tip {κ d μ:ℝ} (M:0<μ):
    Tendsto (localMomentum κ d (μ:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have h0:0≤((μ:ℂ).re):=by simpa using M.le
  have A:=amp_tip_decay (d:=d) M
  have P:=actual_series_derivative d h0 0 (x:=0) (by norm_num)
  have Q:=actual_series_derivative d h0 1 (x:=0) (by norm_num)
  have x:Tendsto (fun v:ℝ=>(v:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have t:Tendsto Complex.ofReal (𝓝[>](0:ℝ)) (𝓝 ((0:ℝ):ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_zero] using t
  have p0:=P.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have q0:=Q.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have C:=((x.const_mul (d:ℂ)).div (x.const_sub 1) (by norm_num)).const_sub ((μ:ℂ)/2)
  have B: Tendsto (fun v:ℝ=>(κ:ℂ)*amp d (μ:ℂ) v*((v:ℂ)*series d (μ:ℂ) 1 v+
      ((μ:ℂ)/2-(d:ℂ)*(v:ℂ)/(1-(v:ℂ)))*series d (μ:ℂ) 0 v)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [mul_zero,zero_mul,sub_zero,add_zero,zero_div,Pi.div_apply] using
      (A.const_mul (κ:ℂ)).mul ((x.mul q0).add (C.mul p0))
  apply B.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v V
  have v0:(v:ℂ)≠0:=ofReal_ne_zero.mpr V.1.ne'
  unfold localMomentum logSlope;field_simp [v0] <;>ring

theorem radial_momentum_tip {κ s d:ℝ} (K:0<κ) (S:0<s):
    Tendsto (radialMomentum κ d (s:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have m:0<2*s/κ:=by positivity
  have mu:μT κ (s:ℂ)=((2*s/κ:ℝ):ℂ):=by unfold μT;push_cast;rfl
  change Tendsto (fun R=>localMomentum κ d (μT κ (s:ℂ)) (tipCoord κ R)) _ _
  rw [mu];exact (local_momentum_tip (κ:=κ) (d:=d) m).comp (tipCoord_tip K)

theorem actual_positive_IR_momentum {κ s R d:ℝ} (K:0<κ) (S:0<s) (H:0<R) (D:1≤d):
    0<(radialMomentum κ d (s:ℂ) R).re:=by
  let F:=fun R:ℝ=>(radialMomentum κ d (s:ℂ) R).re
  have P:∀R>0,HasDerivAt F ((s^2/F2 κ R+6*localMass d)*(radialWave κ d (s:ℂ) R).re) R:=by
    intro r hr
    have q:= (actual_generic_throat K hr d (s:=(s:ℂ)) (by simpa using S.le)).2
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r q).congr_deriv
    have h:(s:ℂ)^2/(F2 κ r:ℂ)+6*(localMass d:ℂ)=
      ((s^2/F2 κ r+6*localMass d:ℝ):ℂ):=by push_cast;rfl
    rw [h];simp [pow_two,Complex.mul_re,Complex.mul_im]
  have POS:∀r>0,0<(s^2/F2 κ r+6*localMass d)*(radialWave κ d (s:ℂ) r).re:=by
    intro r hr
    have a:0<localMass d+1:=by unfold localMass;nlinarith
    have b:0≤localMass d:=mul_nonneg (by linarith) (sub_nonneg.mpr D)
    exact mul_pos (add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos S) (F2_pos K.le hr)) (mul_nonneg (by norm_num) b))
      (actual_real_IR_positive K hr S.le (by linarith)).2
  have strict:StrictMonoOn F (Ioi (0:ℝ)):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro r H;exact (P r H).continuousAt.continuousWithinAt
    · intro r H;rw [interior_Ioi] at H;rw [(P r H).deriv];exact POS r H
  have tip:Tendsto F (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [F,Complex.zero_re,Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp (radial_momentum_tip (d:=d) K S)
  have nonneg:0≤F (R/2):=by
    apply le_of_tendsto tip
    filter_upwards [Ioo_mem_nhdsGT (half_pos H)] with r V
    exact strict.monotoneOn V.1 (half_pos H) V.2.le
  exact nonneg.trans_lt (strict (half_pos H) H (half_lt_self H))

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatHypergeom
