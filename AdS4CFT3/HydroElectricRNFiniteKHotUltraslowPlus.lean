import AdS4CFT3.HydroElectricRNFiniteKHotPolynomialActualGap
import AdS4CFT3.HydroElectricRNFiniteKHotPolarSoundScaling
import AdS4CFT3.HydroElectricRNUltraslowPartnerCore
/-!
# Actual hot RN positive master on every causal ultraslow path
For K→0⁺, s→0, Re s≥0 and s/K→0, no restriction on s/K²
is imposed. The genuine polynomial Wronskian gives the
uniformly controlled inverse of H=G₊−c₊/K, since the affine
coefficients I,B tend to strictly positive real values and
Re(s/K²)≥0. The exact Darboux equation with b→0 and
s²/b→0 therefore yields true K²P₊→−2c₀ for every such
causal path, including exact static s=0.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open HotDarboux Polar

theorem actual_hot_gap_inverse_bounded_ultraslow {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {K:ι→ℝ} {s:ι→ℂ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 0)):
    (∀ᶠ i in l,positiveGap a (K i) ha.le hot (s i)≠0)∧
    ∀ᶠ i in l,‖(positiveGap a (K i) ha.le hot (s i))⁻¹‖≤
      (‖(shearD a:ℂ)‖+1)/((1/2:ℝ)/4):=by
  let I:=fun i=>positiveMoment0 a (K i) ha.le hot (s i)
  let B:=fun i=>positiveGapWeight a (K i) ha.le hot (s i)
  let U:=fun i=>sourceCurve a (K i) (rootP a (K i)) ha.le hot (s i)/(K i:ℂ)
  let z:=fun i=>s i/(K i:ℂ)^2
  let H:=fun i=>positiveGap a (K i) ha.le hot (s i)
  obtain ⟨IL,BL,UL⟩:=positive_gap_moments_limit ha hot Kpos KL SL S R
  have IL':Tendsto I l (𝓝 (((1/2:ℝ):ℂ))):=by simpa only [I,ofReal_div,ofReal_one,ofReal_ofNat] using IL
  have BL':Tendsto B l (𝓝 (c0 a:ℂ)):=BL
  have UL':Tendsto U l (𝓝 (shearD a:ℂ)):=UL
  have Cp:0<c0 a:=by unfold c0;linarith
  have Z:∀ᶠ i in l,0≤(z i).re:=by
    filter_upwards [S] with i Si
    change 0≤(s i/((K i:ℂ)^2)).re
    rw [←ofReal_pow]
    simp only [div_ofReal_re]
    exact div_nonneg Si (sq_nonneg (K i))
  have U0:∀ᶠ i in l,U i≠0:=by
    filter_upwards [S] with i Si
    exact div_ne_zero (curve_nonzero ha.le hot (Kpos i) (roots ha.le (Kpos i).le).1 Si)
      (ofReal_ne_zero.mpr (Kpos i).ne')
  have E:∀ᶠ i in l,H i= -(I i+B i*z i)/U i:=by
    filter_upwards [S] with i Si
    have W:=actual_positive_gap_Wronskian ha hot (Kpos i) Si
    change H i= -(I i+z i*B i)/U i at W
    simpa only [mul_comm (z i) (B i)] using W
  exact gap_inverse_eventually_bounded (by norm_num:0<(1/2:ℝ)) Cp IL' BL' Z UL' U0 E

theorem actual_hot_positive_ultraslow_background {ι:Type*} {l:Filter ι} {a:ℝ}
    (ha:0<a) (hot:a<3) {K:ι→ℝ} {s:ι→ℂ}
    (Kpos:∀i,0<K i) (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (S:∀ᶠ i in l,s i∈closedRight) (R:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 0)):
    Tendsto (fun i=>(K i:ℂ)^2*trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i))
      l (𝓝 (-2*(c0 a:ℂ))) :=by
  let k:=fun i=>(K i:ℂ)
  let p:=fun i=>(rootP a (K i):ℂ)
  let b0:=fun i=>(b (K i) (rootP a (K i)):ℂ)
  let H:=fun i=>positiveGap a (K i) ha.le hot (s i)
  let P:=fun i=>trueHotPolarPlusTrace a (K i) ha.le hot (Kpos i) (s i)
  let v:=fun i=>2*p i*(s i/k i)^2
  have KC:Tendsto k l (𝓝 0):=by
    simpa only [Function.comp_def,ofReal_zero,k] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have PL:Tendsto p l (𝓝 (c0 a:ℂ)):=by
    have T:Tendsto (fun i=>rootP a (K i)) l (𝓝 (rootP a 0)):=((rootP_cont a).tendsto 0).comp KL
    rw [rootP_zero ha.le] at T
    exact (Complex.continuous_ofReal.tendsto _).comp T
  have C:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have BL:Tendsto b0 l (𝓝 0):=by
    have T:= (KC.pow 2).div (PL.const_mul 2) (mul_ne_zero (by norm_num) C)
    simp only [zero_pow (by norm_num:2≠0),zero_div,Pi.div_apply] at T
    exact T.congr' (Eventually.of_forall (fun i=>by unfold b0 b p k;push_cast;rfl))
  have VL:Tendsto v l (𝓝 0):=by
    have T:=(PL.const_mul 2).mul (R.pow 2)
    simpa only [v,k,zero_pow (by norm_num:2≠0),mul_zero] using T
  obtain ⟨HN,HB⟩:=actual_hot_gap_inverse_bounded_ultraslow ha hot Kpos KL SL S R
  have B:∀i,2*p i*b0 i=k i^2:=by
    intro i
    have pp:0<rootP a (K i):=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha.le (Kpos i).le).2.1
    change 2*(rootP a (K i):ℂ)*(b (K i) (rootP a (K i)):ℂ)=(K i:ℂ)^2
    exact_mod_cast b_identity (K:=K i) pp.ne'
  apply ultraslow_partner_scaled_limit PL BL VL HN HB (Eventually.of_forall B)
  filter_upwards [S] with i Si
  have k0:k i≠0:=ofReal_ne_zero.mpr (Kpos i).ne'
  let g:=greenCurve a (K i) (rootP a (K i)) ha.le hot (s i)
  have T:=true_hot_plus_trace_identity ha hot (Kpos i) Si
  have EQ:(b0 i*g-k i/2-s i^2)*P i=b0 i+p i/k i-g:=by
    push_cast at T
    exact T
  exact ultraslow_partner_rewrite k0 (B i) EQ

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
