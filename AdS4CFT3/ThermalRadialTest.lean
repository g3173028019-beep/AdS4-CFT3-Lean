import AdS4CFT3.ThermalStandardResponse

/-! The true H² angular eigenwave expressed in area radius h=cosh r;
the ODE supplies a global h^{-1/2} slope bound even at the polar origin. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def stdTest (xi h:ℝ):ℂ:=sphericalMode xi (Real.arcosh (max 1 h))
def stdSlope (xi h:ℝ):ℂ:=if 1<h then sphericalK xi (Real.arcosh h) else 0
def slopeConst (xi:ℝ):ℝ:=‖-(horoExp xi)‖+waveConst xi+‖(angularSpec xi:ℂ)‖
lemma slopeConst_nonneg (xi:ℝ):0≤slopeConst xi:=by unfold slopeConst;positivity [waveConst_nonneg xi]
lemma stdTest_cont (xi:ℝ):Continuous (stdTest xi):=by
  have C:Continuous (fun h:ℝ=>Real.arcosh (max 1 h)):=Real.continuousOn_arcosh.comp_continuous (continuous_const.max continuous_id) (fun x=>show (1:ℝ)≤max 1 x from le_max_left _ _)
  exact (continuous_iff_continuousAt.mpr fun t=>(spherical_dt xi t).continuousAt).comp C
lemma stdSlope_meas (xi:ℝ):Measurable (stdSlope xi):=by
  have M:Measurable (sphericalT xi):=(continuous_iff_continuousAt.mpr fun t=>(spherical_dtt xi t).continuousAt).measurable
  have A:Measurable Real.arcosh:=by unfold Real.arcosh;fun_prop
  unfold stdSlope sphericalK;exact Measurable.ite measurableSet_Ioi ((M.comp A).div (Complex.continuous_ofReal.measurable.comp (Real.continuous_sinh.measurable.comp A))) measurable_const
lemma stdSlope_con {h:ℝ}(H:1<h)(xi:ℝ):ContinuousAt (stdSlope xi) h:=by
  have P:=Real.arcosh_pos H
  have C:ContinuousAt (fun x=>sphericalK xi (Real.arcosh x)) h:=((spherical_dtt xi _).continuousAt.div (Complex.continuous_ofReal.comp Real.continuous_sinh).continuousAt (Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr P).ne')).comp (Real.hasDerivAt_arcosh H).continuousAt
  apply C.congr_of_eventuallyEq;filter_upwards [Ioi_mem_nhds H] with x hx using if_pos hx
lemma stdTest_one (xi:ℝ):stdTest xi 1=1:=by simp [stdTest,spherical_zero]
lemma stdSlope_cone (xi:ℝ){t:ℝ}(ht:0<t):stdSlope xi (Real.cosh t)=sphericalK xi t:=by rw[stdSlope,if_pos (Real.one_lt_cosh.mpr ht.ne'),Real.arcosh_cosh ht.le]
lemma stdTest_deriv (xi:ℝ){h:ℝ}(H:1<h):HasDerivAt (stdTest xi) (stdSlope xi h) h:=by
  have D:= (spherical_dt xi (Real.arcosh h)).scomp h (Real.hasDerivAt_arcosh H)
  have R: (fun x=>sphericalMode xi (Real.arcosh x)) =ᶠ[𝓝 h] stdTest xi:=by filter_upwards [Ioi_mem_nhds H] with x hx using (show _=(stdTest xi x) by simp only[stdTest,max_eq_right (le_of_lt (show 1<x from hx))])
  apply (D.congr_of_eventuallyEq R.symm).congr_deriv
  rw[stdSlope,if_pos H,sphericalK,Real.sinh_arcosh H.le,Complex.real_smul,Complex.ofReal_inv];ring
lemma stdTest_growth (xi:ℝ){h:ℝ}(H:1≤h):‖stdTest xi h‖≤Real.sqrt 2*Real.sqrt h:=by
  let t:=Real.arcosh h;have P:0≤t:=Real.arcosh_nonneg H
  rw[stdTest,max_eq_right H];apply (growth_spherical xi P).trans
  have X:Real.exp t≤2*h:=by rw[←Real.cosh_add_sinh,←Real.cosh_arcosh H];linarith [Real.sinh_lt_cosh t]
  rw[←Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.exp_half];exact Real.sqrt_le_sqrt X
lemma sphericalK_bound (xi:ℝ){t:ℝ}(ht:0<t):‖sphericalK xi t‖≤slopeConst xi*Real.exp (-t/2):=by
  have A:=congrArg norm (spherical_recur xi ht);rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at A
  have V:= (norm_sub_le (sphericalT xi t-sphericalTT xi t) ((angularSpec xi:ℂ)*sphericalMode xi t)).trans (add_le_add (norm_sub_le _ _) (le_refl _))
  rw[norm_mul] at V
  have W:Real.exp t*‖sphericalK xi t‖≤slopeConst xi*Real.exp (t/2):=by
    rw[A];apply V.trans;unfold slopeConst;rw[add_mul,add_mul];gcongr
    · exact growth_sphericalT xi ht.le
    · exact growth_sphericalTT xi ht.le
    · exact growth_spherical xi ht.le
  apply (mul_le_mul_iff_right₀ (Real.exp_pos t)).mp
  convert W using 1;rw[mul_left_comm,←Real.exp_add];congr 2;ring
lemma stdSlope_growth (xi:ℝ){h:ℝ}(H:1<h):‖stdSlope xi h‖≤slopeConst xi*h^(-(1/2):ℝ):=by
  have T:=Real.arcosh_pos H;rw[stdSlope,if_pos H];apply (sphericalK_bound xi T).trans
  apply mul_le_mul_of_nonneg_left _ (slopeConst_nonneg xi)
  rw[show -Real.arcosh h/2=Real.arcosh h*(-(1/2):ℝ) by ring,Real.exp_mul]
  apply Real.rpow_le_rpow_of_nonpos (by linarith)
  · rw[Real.exp_arcosh H.le];linarith [Real.sqrt_nonneg (h^2-1)]
  · norm_num
lemma stdSlope_uniform (xi h:ℝ):‖stdSlope xi h‖≤slopeConst xi:=by
  by_cases H:1<h
  · apply (stdSlope_growth xi H).trans;exact mul_le_of_le_one_right (slopeConst_nonneg xi) (Real.rpow_le_one_of_one_le_of_nonpos H.le (by norm_num))
  · simp only[stdSlope,if_neg H,norm_zero];exact slopeConst_nonneg _

#print axioms stdSlope_growth
end
end AdS4CFT3.Scalar.Thermal
