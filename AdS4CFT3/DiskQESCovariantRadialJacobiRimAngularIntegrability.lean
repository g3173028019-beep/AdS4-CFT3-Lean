import AdS4CFT3.DiskQESCovariantRadialJacobiModeAngularForce

/-! # True positive-mode angular force is integrable at the conformal rim

The actual measured completed height moment obeys the
physical cubic squared Hardy bound. Its height is thus
O(t^{3/2}), not assumed cubic for this step. Multiplication
by the actual angular weight O(t^{-2}) gives an
integrable t^{-1/2} upper bound. Since the exact mixed
normal angular Jacobi entries are bounded, every mode's
angular lower-order force is genuinely L¹ at the rim.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem angular_weight_height_rim_abs_bound {v:ℝ→ℝ} {C:ℝ} (C0:0≤C)
    (H:∀t∈Ioo (0:ℝ) (1/2),v t^2≤C*t^3) {t:ℝ} (T:t∈Ioo (0:ℝ) (1/2)):
    |angularWeight t*v t|≤(2*sqrt C)/sqrt t:=by
  have T0:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans (by norm_num)⟩
  have A:0<ang t:=ang_pos T0
  have W:0<sqrt t:=sqrt_pos.mpr T.1
  have J:|v t|≤sqrt C*t*sqrt t:=by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (sqrt_nonneg C) T.1.le) (sqrt_nonneg t))).mp
    rw [sq_abs,mul_pow,mul_pow,sq_sqrt C0,sq_sqrt T.1.le]
    exact (H t T).trans_eq (by ring)
  have G:(1/2:ℝ)≤ang t:=by
    unfold ang
    have E:=pow_le_pow_left₀ T.1.le T.2.le 2
    norm_num at E
    linarith only [E]
  have P:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) A)
  rw [abs_mul,abs_of_pos P]
  unfold angularWeight
  calc
    _≤1/(t^2*ang t)*(sqrt C*t*sqrt t):=mul_le_mul_of_nonneg_left J (one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) A)).le
    _=sqrt C/(sqrt t*ang t):=by
      field_simp [T.1.ne',W.ne',A.ne']
      rw [sq_sqrt T.1.le]
      ring
    _≤sqrt C/(sqrt t*(1/2:ℝ)):=div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left G W.le)
    _=(2*sqrt C)/sqrt t:=by ring

theorem angular_weight_height_rim_integrable {v:ℝ→ℝ} {C:ℝ} (C0:0≤C)
    (VC:ContinuousOn v (Ioo (0:ℝ) (1/2))) (H:∀t∈Ioo (0:ℝ) (1/2),v t^2≤C*t^3):
    IntegrableOn (fun t=>angularWeight t*v t) (Ioo (0:ℝ) (1/2)) volume:=by
  have E:ContinuousOn angularWeight (Ioo (0:ℝ) (1/2)):=fun t T=>
    (jacobi_angular_weight_d ⟨T.1,T.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt
  have I:IntervalIntegrable (fun t:ℝ=>t^(-(1/2:ℝ))) volume 0 (1/2):=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have I0:=((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1/2)).mp I).const_mul (2*sqrt C)
  apply I0.mono' ((E.mul VC).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  change |angularWeight t*v t|≤2*sqrt C*t^(-(1/2:ℝ))
  rw [rpow_neg T.1.le,←sqrt_eq_rpow,←div_eq_mul_inv]
  exact angular_weight_height_rim_abs_bound C0 H T

theorem rim_bounded_mul_integrable {f b:ℝ→ℝ} (I:IntegrableOn f (Ioo (0:ℝ) (1/2)) volume)
    (M:Measurable b) {C:ℝ} (B:∀t∈Ioo (0:ℝ) (1/2),‖b t‖≤C):
    IntegrableOn (fun t=>b t*f t) (Ioo (0:ℝ) (1/2)) volume:=by
  apply (I.norm.const_mul C).mono' (M.aestronglyMeasurable.mul I.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  change ‖b t*f t‖≤C*‖f t‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (B t T) (norm_nonneg _)

theorem SmallActualCovariantRadialSolution.classical_mode_angular_force_rim_integrable {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u:SmallRadialWeakNormal S) (q:ℕ) (β:ℝ) {v w:ℝ→ℝ}
    (V:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 0 q β) (S.jacobiHeightRadialMoment u 0 q β) v)
    (W:GlobalMeasuredC1Mode (S.jacobiHeightMoment u 1 q β) (S.jacobiHeightRadialMoment u 1 q β) w) (j:Fin 5):
    IntegrableOn (S.classicalModeAngularHeightForce q j v w) (Ioo (0:ℝ) (1/2)) volume:=by
  obtain ⟨_,_,_,HV,_⟩:=S.global_actual_jacobi_height_mode_energy u 0 q β V
  obtain ⟨_,_,_,HW,_⟩:=S.global_actual_jacobi_height_mode_energy u 1 q β W
  have VC:ContinuousOn v (Ioo (0:ℝ) (1/2)):=fun t T=>(V.C1 t ⟨T.1,T.2.trans (by norm_num)⟩).1.continuousAt.continuousWithinAt
  have WC:ContinuousOn w (Ioo (0:ℝ) (1/2)):=fun t T=>(W.C1 t ⟨T.1,T.2.trans (by norm_num)⟩).1.continuousAt.continuousWithinAt
  have I:=angular_weight_height_rim_integrable (by positivity : 0≤(2*π)*‖u 0‖^2*(4/9)) VC HV
  have J:=angular_weight_height_rim_integrable (by positivity : 0≤(2*π)*‖u 1‖^2*(4/9)) WC HW
  have A:=rim_bounded_mul_integrable I (S.mode_jacobi_coefficient_continuous 2 j).measurable
    (fun t _=>S.actual_jacobi_coefficient_bound 2 j (t,0))
  have B:=rim_bounded_mul_integrable J (S.mode_jacobi_coefficient_continuous 4 j).measurable
    (fun t _=>S.actual_jacobi_coefficient_bound 4 j (t,0))
  apply ((A.add B).const_mul ((q:ℝ)^2)).congr
  exact ae_of_all _ fun t=>by
    change (q:ℝ)^2*(S.modeJacobiCoefficient 2 j t*(angularWeight t*v t)+
      S.modeJacobiCoefficient 4 j t*(angularWeight t*w t))=S.classicalModeAngularHeightForce q j v w t
    unfold SmallActualCovariantRadialSolution.classicalModeAngularHeightForce
    ring

#print axioms SmallActualCovariantRadialSolution.classical_mode_angular_force_rim_integrable
end AdS4CFT3.DiskQES.Covariant
