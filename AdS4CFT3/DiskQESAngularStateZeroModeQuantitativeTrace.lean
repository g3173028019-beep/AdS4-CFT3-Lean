import AdS4CFT3.DiskQESAngularStateZeroModeHeightBound
import AdS4CFT3.DiskQESAngularStateClosedModeHeight

/-!
# Quantitative zero-mode response to actual measured L² state force
The exact natural tail current and its L² estimate imply
a source-controlled global bound, not merely compactness
of the zero-mode height. The physical degenerate axis
still admits a finite height. Near the vacuum conformal
rim the same tail-current bound directly gives a cubic
height with no angular-energy denominator.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_state_zero_mode_height_source_bound {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode 0 F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1)))
    (L : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |v t|≤2*sqrt (∫s in Ioo (0:ℝ) 1,F s^2) := by
  let K:=sqrt (∫s in Ioo (0:ℝ) 1,F s^2)
  let G:=fun x:ℝ=>K*(1-x)^(-(1/2:ℝ))
  have KN:0≤K:=sqrt_nonneg _
  have Z:Ioo (0:ℝ) t⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right T.2.le
  have KI:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have GI:IntervalIntegrable G volume 0 1:=by
    have I:=((KI.comp_sub_left 1).symm).const_mul K
    simpa only [G,sub_self,sub_zero] using I
  have GD:IntegrableOn G (Ioo (0:ℝ) 1) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp GI
  have D:=actual_state_zero_mode_slope_integrable V R F0
  have DT:IntervalIntegrable (deriv v) volume 0 t:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le T.1.le).mpr (D.mono_set Z)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto T.1
    (fun x X=>(V.C1 x (Z X)).1.hasDerivAt) DT L
    ((V.C1 t T).1.continuousAt.continuousWithinAt.tendsto)
  rw [sub_zero,intervalIntegral.integral_of_le T.1.le,integral_Ioc_eq_integral_Ioo] at H
  have A:∀x∈Ioo (0:ℝ) 1,‖deriv v x‖≤G x:=by
    intro x X
    rw [Real.norm_eq_abs]
    unfold G
    rw [rpow_neg (sub_nonneg.mpr X.2.le),←sqrt_eq_rpow,←div_eq_mul_inv]
    have X2:x^2≤1:=pow_le_one₀ X.1.le X.2.le
    have E:K*x^2≤K:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left X2 KN
    exact (actual_state_zero_mode_slope_bound V R F0 X).trans (div_le_div_of_nonneg_right E (sqrt_nonneg _))
  have M:(∫x in Ioo (0:ℝ) t,‖deriv v x‖)≤∫x in Ioo (0:ℝ) 1,G x:=
    (setIntegral_mono_on ((D.mono_set Z).norm) (GD.mono_set Z) measurableSet_Ioo
      (fun x X=>A x (Z X))).trans
      (setIntegral_mono_set GD (by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x X
        exact mul_nonneg KN (rpow_nonneg (sub_nonneg.mpr X.2.le) _)) (ae_of_all _ Z))
  have E:(∫x in Ioo (0:ℝ) 1,G x)=2*K:=by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
    unfold G
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left (fun x:ℝ=>x^(-(1/2:ℝ))) 1]
    norm_num only [sub_self,sub_zero]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1/2:ℝ))),one_rpow,Real.zero_rpow (by norm_num : -(1/2:ℝ)+1≠0),sub_zero]
    ring
  rw [←H,←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (M.trans_eq E)

theorem actual_state_zero_mode_height_source_rim {F f g v : ℝ→ℝ}
    (V : GlobalStatePhysicalMode 0 F f g v)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume)
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1)))
    (L : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) {t : ℝ} (T : 0<t) (T1 : t≤1/2):
    |v t|≤(2/3)*sqrt (∫s in Ioo (0:ℝ) 1,F s^2)*t^3 := by
  let K:=sqrt (∫s in Ioo (0:ℝ) 1,F s^2)
  have KN:0≤K:=sqrt_nonneg _
  have Z:Ioo (0:ℝ) t⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right (T1.trans (by norm_num))
  have D:IntegrableOn (deriv v) (Ioo (0:ℝ) t) volume:=(actual_state_zero_mode_slope_integrable V R F0).mono_set Z
  have DT:IntervalIntegrable (deriv v) volume 0 t:=(intervalIntegrable_iff_integrableOn_Ioo_of_le T.le).mpr D
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto T
    (fun x X=>(V.C1 x (Z X)).1.hasDerivAt) DT L
    ((V.C1 t ⟨T,T1.trans_lt (by norm_num)⟩).1.continuousAt.continuousWithinAt.tendsto)
  rw [sub_zero,intervalIntegral.integral_of_le T.le,integral_Ioc_eq_integral_Ioo] at H
  have E:∀x∈Ioo (0:ℝ) t,‖deriv v x‖≤2*K*x^2:=by
    intro x X
    have Y:=Z X
    rw [Real.norm_eq_abs]
    apply (actual_state_zero_mode_slope_bound V R F0 Y).trans
    have S:1/2≤sqrt (1-x):=by
      apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (sqrt_nonneg _)).mp
      rw [sq_sqrt (sub_nonneg.mpr Y.2.le)]
      linarith only [X.2,T1]
    apply (div_le_iff₀ (sqrt_pos.mpr (sub_pos.mpr Y.2))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left S (by positivity : 0≤2*K*x^2)]
  have C:IntegrableOn (fun x:ℝ=>2*K*x^2) (Ioo (0:ℝ) t) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le T.le).mp
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)
  have M:=setIntegral_mono_on D.norm C measurableSet_Ioo E
  have J:(∫x in Ioo (0:ℝ) t,2*K*x^2)=(2/3)*K*t^3:=by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le T.le,intervalIntegral.integral_const_mul,integral_pow]
    ring
  rw [←H,←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (M.trans_eq J)

#print axioms actual_state_zero_mode_height_source_bound
#print axioms actual_state_zero_mode_height_source_rim
end AdS4CFT3.DiskQES.Angular
