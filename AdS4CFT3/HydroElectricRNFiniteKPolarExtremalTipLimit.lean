import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTipLimitBounds
/-! Actual compact extremal slope horizon limit. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

/-- True derivative value of the actual compact extremal master
at the horizon, from two oscillatory primitive estimates. -/
theorem ext_slope_limit {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extLightSlope K c s Y) (𝓝[>](0:ℝ))
      (𝓝 (loadP 3 K c 0*H/(2*s))):=by
  obtain ⟨C,C0,Cb⟩:=ext_second_source_small K0 rt S s0 A
  have R:Tendsto (fun x=>extG K c s Y x-2*s*(extF K c Y x-2*s*extLightSlope K c s Y x))
      (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply squeeze_zero_norm' (a:=fun x=>C*x)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
      have W:=weighted_primitive_bound (s:=w 3 s) (F:=extSecondResidual K c s Y)
        (G:=extSecondSource K c s Y) (n:=2) X C0
        ((ext_weight_order S).mono Ioo_subset_Ioc_self)
        (fun y Q=>ext_secondResidualD K0 rt S s0 A Q) Cb (ext_secondResidual_tip K0 rt S A)
      have p0:=ext_p_nonzero ⟨X.1,X.2.le⟩
      have P:0<p 3 x:=ext_f_pos (reverse_chart ⟨X.1,X.2.le⟩)
      have w0:=norm_pos_iff.mpr (w_nonzero 3 s x)
      have identity:extSecondResidual K c s Y x=w 3 s x*(p 3 x:ℂ)*
        (extG K c s Y x-2*s*(extF K c Y x-2*s*extLightSlope K c s Y x)):=by
        unfold extSecondResidual extFirstResidual extLightSlope
        field_simp [p0] <;>ring
      rw [identity,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P] at W
      apply le_of_mul_le_mul_left ?_ (mul_pos w0 P)
      exact W.trans (calc ‖w 3 s x‖*C*x^(2+1)=‖w 3 s x‖*(C*x)*x^2:=by ring
        _≤‖w 3 s x‖*(C*x)*p 3 x:=mul_le_mul_of_nonneg_left (ext_p_lower X) (mul_nonneg w0.le (mul_nonneg C0 X.1.le))
        _=‖w 3 s x‖*p 3 x*(C*x):=by ring)
    · have t:Tendsto (fun x:ℝ=>x) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using t.const_mul C
  have G:=ext_G_tip K0 rt S A
  have F:=ext_F_tip K0 rt A
  have B:=((G.sub R).div_const (2*s))
  have Z:Tendsto (fun x=>extF K c Y x-2*s*extLightSlope K c s Y x)
    (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [sub_self,zero_div] using B.congr' (Eventually.of_forall (fun x=>by
      field_simp [s0] <;>ring))
  have W:=(F.sub Z).div_const (2*s)
  simpa only [sub_zero] using W.congr' (Eventually.of_forall (fun x=>by
    field_simp [s0] <;>ring))

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
