import AdS4CFT3.ThermalRadialTest

/-! Uniform removal of the Δ=2 bulk-of-the-cone regulator, including
grazing radial directions and real frequency. The weighted Cauchy majorant
is evaluated exactly by the transverse quartic integral. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def weightedCauchy (a b h:ℝ):ℝ:=h^(-(1/2):ℝ)*cauchyWindow a b h
lemma weightedCauchy_mass {a b:ℝ}(hb:0<b):(∫h in Ioi (0:ℝ),weightedCauchy a b h)=nullProfile a b:=by
  have X:=integral_comp_rpow_Ioi_of_pos (g:=fun x:ℝ=>cauchyWindow a b (x^2)) (show (0:ℝ)<1/2 by norm_num)
  have E(h:ℝ)(H:0<h):((1/2:ℝ)*h^((1/2:ℝ)-1)) • cauchyWindow a b ((h^(1/2:ℝ))^2)=(1/2:ℝ)*weightedCauchy a b h:=by
    rw[show (1/2:ℝ)-1= -(1/2) by norm_num,←Real.sqrt_eq_rpow,Real.sq_sqrt H.le,smul_eq_mul,weightedCauchy];ring
  rw[setIntegral_congr_fun (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun h H=>E h H),integral_const_mul] at X
  have Y:=integral_comp_abs (f:=fun x:ℝ=>cauchyWindow a b (x^2));simp only[sq_abs,cauchyQuartic_norm hb] at Y
  linear_combination 2*X-Y
lemma weightedCauchy_int {a b:ℝ}(hb:0<b):IntegrableOn (weightedCauchy a b) (Ioi 0):=Integrable.of_integral_ne_zero (by rw[weightedCauchy_mass hb];exact (profile_pos hb).ne')
lemma window_nn {b:ℝ}(hb:0≤b)(a h:ℝ):0≤cauchyWindow a b h:=by unfold cauchyWindow;positivity
lemma cone_pos_width {t σ:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi):0<coneWidth t σ:=mul_pos (Real.sinh_pos_iff.mpr ht) (Real.sin_pos_of_pos_of_lt_pi hσ.1 hσ.2)
lemma cone_profile_decay {σ t:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi)(hc:Real.cos σ< -(1/2:ℝ)):
    nullProfile (coneCenter t σ) (coneWidth t σ)≤2*Real.pi*Real.exp (-t/2):=by
  let a:=coneCenter t σ;let b:=coneWidth t σ;have B:0<b:=cone_pos_width ht hσ
  have Q:Real.exp t/4≤chordSize a b:=by
    apply le_trans _ (size_gt_abs B).le;apply le_trans _ (le_abs_self _)
    unfold a coneCenter;rw[←Real.cosh_add_sinh];nlinarith [Real.sinh_lt_cosh t,mul_lt_mul_of_pos_left hc (Real.cosh_pos t)]
  apply (nullProfile_le B).trans
  have H:=Real.rpow_le_rpow_of_nonpos (show 0<Real.exp t/4 by positivity) Q (show -(1/2:ℝ)≤0 by norm_num)
  have V:(4:ℝ)^(-(1/2):ℝ)=1/2:=by rw[Real.rpow_neg (by norm_num:0≤(4:ℝ)),←Real.sqrt_eq_rpow];norm_num
  rw[Real.div_rpow (Real.exp_pos _).le (by norm_num:0≤(4:ℝ)),←Real.exp_mul,V,show t*(-(1/2):ℝ)= -t/2 by ring] at H
  calc _≤Real.pi*(Real.exp (-t/2)/(1/2)):=mul_le_mul_of_nonneg_left H Real.pi_pos.le
       _=_:=by ring

def slopeWindow (xi σ t h:ℝ):ℂ:=stdSlope xi h*Complex.ofReal (cauchyWindow (coneCenter t σ) (coneWidth t σ) h)
def slopeProj (xi σ t:ℝ):ℂ:=∫h in Ioi (1:ℝ),slopeWindow xi σ t h
lemma slopeWindow_meas (xi σ:ℝ):Measurable (fun p:ℝ×ℝ=>slopeWindow xi σ p.1 p.2):=by
  unfold slopeWindow;apply ((stdSlope_meas xi).comp measurable_snd).mul;unfold cauchyWindow coneCenter coneWidth;fun_prop
lemma slopeProj_meas (xi σ:ℝ):Measurable (slopeProj xi σ):=(slopeWindow_meas xi σ).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi 1)) |>.measurable
lemma slopeWindow_bound (xi:ℝ){σ t h:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi)(H:1<h):
    ‖slopeWindow xi σ t h‖≤slopeConst xi*weightedCauchy (coneCenter t σ) (coneWidth t σ) h:=by
  have B:=cone_pos_width ht hσ
  rw[slopeWindow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (window_nn B.le _ _),weightedCauchy,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (stdSlope_growth xi H) (window_nn B.le _ _)
lemma slopeProj_bound (xi:ℝ){σ t:ℝ}(ht:0<t)(hσ:σ∈Ioo 0 Real.pi):
    ‖slopeProj xi σ t‖≤slopeConst xi*nullProfile (coneCenter t σ) (coneWidth t σ):=by
  let a:=coneCenter t σ;let b:=coneWidth t σ;have B:0<b:=cone_pos_width ht hσ
  have W:=weightedCauchy_int (a:=a) B
  have S:Ioi (1:ℝ)⊆Ioi 0:=Ioi_subset_Ioi (by norm_num)
  have U:=norm_integral_le_of_norm_le ((W.mono_set S).const_mul (slopeConst xi)) (ae_restrict_mem measurableSet_Ioi |>.mono fun h H=>slopeWindow_bound xi ht hσ H)
  have Q:(∫h in Ioi (1:ℝ),weightedCauchy a b h)≤∫h in Ioi (0:ℝ),weightedCauchy a b h:=by
    apply setIntegral_mono_set W _ (Eventually.of_forall fun _ H=>S H)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h H;exact mul_nonneg (Real.rpow_nonneg (le_of_lt (show 0<h from H)) _) (window_nn B.le _ _)
  rw[weightedCauchy_mass B] at Q
  apply U.trans;rw[integral_const_mul];exact mul_le_mul_of_nonneg_left Q (slopeConst_nonneg _)

/-- The full radial slope term of the Δ=2 discontinuity converges with
the regulator inside both spacetime integrals, also at real frequency. -/
theorem integrated_slope {ω:ℂ}(hω:0≤ω.im)(xi:ℝ):
    Tendsto (fun σ=>∫t in Ioi (0:ℝ),boostPhase ω t*slopeProj xi σ t) (𝓝[<] Real.pi)
    (𝓝 ((Real.pi:ℂ)*(∫t in Ioi (0:ℝ),boostPhase ω t*sphericalK xi t))):=by
  let C:=slopeConst xi*(2*Real.pi);let D:=fun t:ℝ=>C*Real.exp (-(1/2:ℝ)*t)
  have DI:IntegrableOn D (Ioi 0):=(integrableOn_exp_mul_Ioi (show -(1/2:ℝ)<0 by norm_num) 0).const_mul C
  have Cos:∀ᶠ σ in 𝓝[<] Real.pi,Real.cos σ< -(1/2:ℝ):=(Real.continuous_cos.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=Real.pi) (s:=Iio Real.pi))).eventually_lt_const (by rw[Real.cos_pi];norm_num)
  have J:Tendsto (fun σ=>∫t in Ioi (0:ℝ),boostPhase ω t*slopeProj xi σ t) (𝓝[<] Real.pi) (𝓝 (∫t in Ioi (0:ℝ),(Real.pi:ℂ)*(boostPhase ω t*sphericalK xi t))):=by
    apply tendsto_integral_filter_of_dominated_convergence D _ _ DI
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have T:0<t:=ht;have L:=(conformal_cone_delta T (stdSlope_meas xi) (slopeConst xi) (stdSlope_uniform xi) (stdSlope_con (Real.one_lt_cosh.mpr T.ne') xi)).const_mul (boostPhase ω t)
      rw[stdSlope_cone xi T,show boostPhase ω t*(sphericalK xi t*(Real.pi:ℂ))=(Real.pi:ℂ)*(boostPhase ω t*sphericalK xi t) by ring] at L;exact L
    · filter_upwards with σ;exact ((continuous_iff_continuousAt.mpr fun t=>(boost_deriv ω t).continuousAt).measurable.mul (slopeProj_meas xi σ)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos,Cos] with σ hσ hc;filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have T:0<t:=ht;rw[norm_mul];apply (mul_le_of_le_one_left (norm_nonneg _) (boost_norm hω T.le)).trans
      apply (slopeProj_bound xi T hσ).trans;unfold D C;rw[mul_assoc,show -(1/2:ℝ)*t= -t/2 by ring];exact mul_le_mul_of_nonneg_left (cone_profile_decay T hσ hc) (slopeConst_nonneg _)
  rwa[integral_const_mul] at J

#print axioms integrated_slope
end
end AdS4CFT3.Scalar.Thermal
