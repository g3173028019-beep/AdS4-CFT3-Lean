import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTipSlopeForcing
/-! Bounded compact extremal slope from the first residual. -/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open AdS4CFT3.Scalar.Thermal Jost
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

theorem ext_slope_bounded {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    ∃B:ℝ,0≤B∧∀x∈Ioo (0:ℝ) 1,‖extLightSlope K c s Y x‖≤B:=by
  obtain ⟨C,C0,G⟩:=ext_G_bound K0 rt S A
  obtain ⟨B,B0,Bd⟩:=ext_source_bounds K0 rt A
  refine ⟨(B^2+C)/(2*‖s‖),by positivity,?_⟩
  intro x X
  have W:=weighted_primitive_bound (s:=w 3 s) (F:=extFirstResidual K c s Y)
    (G:=extG K c s Y) (n:=1) X C0
    ((ext_weight_order S).mono Ioo_subset_Ioc_self)
    (fun y Q=>ext_firstResidualD K0 rt S s0 A Q)
    (by simpa only [pow_one] using G) (ext_firstResidual_tip K0 rt S A)
  have w0:=norm_pos_iff.mpr (w_nonzero 3 s x)
  have p0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  have P:0<p 3 x:=ext_f_pos (reverse_chart ⟨X.1,X.2.le⟩)
  have identity:extFirstResidual K c s Y x=w 3 s x*(p 3 x:ℂ)*
      (extF K c Y x-2*s*extLightSlope K c s Y x):=by
    unfold extFirstResidual extLightSlope
    field_simp [p0] <;>ring
  rw [identity,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P] at W
  have Z:‖extF K c Y x-2*s*extLightSlope K c s Y x‖≤C:=by
    apply le_of_mul_le_mul_left ?_ (mul_pos w0 P)
    have h:=mul_le_mul_of_nonneg_left (ext_p_lower X) (mul_nonneg w0.le C0)
    calc ‖w 3 s x‖*p 3 x*‖extF K c Y x-2*s*extLightSlope K c s Y x‖
      ≤‖w 3 s x‖*C*x^(1+1):=W
      _≤‖w 3 s x‖*p 3 x*C:=by
        calc ‖w 3 s x‖*C*x^(1+1) = (‖w 3 s x‖*C)*x^2 := by ring
             _ ≤ (‖w 3 s x‖*C)*p 3 x := h
             _ = ‖w 3 s x‖*p 3 x*C := by ring
  have F:‖extF K c Y x‖≤B^2:=by
    unfold extF
    rw [norm_mul,pow_two]
    exact mul_le_mul (Bd x ⟨X.1.le,X.2.le⟩).2.1 (Bd x ⟨X.1.le,X.2.le⟩).1 (norm_nonneg _) B0
  apply (le_div_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr s0))).mpr
  have D:=norm_sub_le (extF K c Y x) (extF K c Y x-2*s*extLightSlope K c s Y x)
  rw [show extF K c Y x-(extF K c Y x-2*s*extLightSlope K c s Y x)=2*s*extLightSlope K c s Y x by ring,
    norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at D
  nlinarith only [D,F,Z]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
