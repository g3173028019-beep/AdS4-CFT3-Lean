import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdIncoherent
/-!
# Strictly positive true subleading reactive extremal optical coefficient

At zero frequency the partner kernel is nonnegative real,
so every actual Picard iterate and the selected horizon-unit
partner are real. Its UV slope is real and nonnegative.
The true coefficient of s in σ(s)−1/s is consequently
a real number in (0,1], given exactly by the static partner
field divided by its field plus slope. This is a property
of the actual normalized radial field, not a fit.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open AdS4CFT3.Scalar.Thermal Jost

lemma complex_interval_im_zero {f:ℝ→ℂ}
    (I:IntervalIntegrable f volume 0 1) (N:∀x∈Ioc (0:ℝ) 1,(f x).im=0):
    (∫x in (0:ℝ)..1,f x).im=0:=by
  have J:IntegrableOn f (Ioc (0:ℝ) 1) volume:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num:(0:ℝ)≤1)).mp I
  have E:(∫x in Ioc (0:ℝ) 1,(f x).im)=(∫x in Ioc (0:ℝ) 1,f x).im:=integral_im (𝕜:=ℂ) J
  rw [intervalIntegral.integral_of_le (by norm_num),←E]
  have eq:(fun x=>(f x).im)=ᵐ[volume.restrict (Ioc (0:ℝ) 1)]fun _=>0:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x X
    exact N x X
  rw [integral_congr_ae eq]
  simp

lemma threshold_static_action_real {h:ℝ→ℂ} (C:Continuous h) {x:ℝ} (X:x∈Icc 0 1)
    (H:∀y∈Icc (0:ℝ) 1,(h y).im=0):
    (thresholdAction 0 h x).im=0:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have I:=threshold_driving_integrable S C X (show (0:ℝ)≤1 by norm_num) le_rfl le_rfl
  unfold thresholdAction
  apply complex_interval_im_zero I
  intro y Y
  obtain ⟨v,_,E⟩:=optical_threshold_static_positive X y
  unfold thresholdDriving
  rw [E]
  simp [mul_im,H y ⟨Y.1.le,Y.2⟩]

lemma threshold_static_iter_real (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,(thresholdIterations 1 n 0 x).im=0:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  induction n with
  | zero=>intro x X;simp [thresholdIterations]
  | succ n ih=>
    intro x X
    rw [threshold_iteration_step 1 0 n X,Complex.add_im,Complex.one_im,
      threshold_static_action_real (threshold_iteration_continuous 1 S n) X ih,add_zero]

lemma threshold_static_solution_real {x:ℝ} (X:x∈Icc 0 1):
    (thresholdSelected 1 0 x).im=0:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have T:Filter.Tendsto (fun n=>thresholdIterations 1 n 0 x) atTop (𝓝 (thresholdSelected 1 0 x)):=
    (threshold_selected_uniform 1 X).tendsto_at S
  have R:Tendsto (fun n=>(thresholdIterations 1 n 0 x).im) atTop (𝓝 (thresholdSelected 1 0 x).im):=
    (Complex.continuous_im.tendsto _).comp T
  have E:Tendsto (fun n=>(thresholdIterations 1 n 0 x).im) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun n=>(threshold_static_iter_real n x X).symm)
  exact tendsto_nhds_unique R E

lemma threshold_static_UV_slope_real:(thresholdUVSlope 1 0).im=0:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  let P:=optical_partner_patch S
  have C:Continuous (thresholdSelected 1 0):=(threshold_selected_spec 1 S).continuous
  have B0:0≤thresholdAmplitudeCap 1:=by unfold thresholdAmplitudeCap;positivity [weight_pos thresholdRate 0 1]
  have I:=P.driving_int C.continuousOn B0 (fun x X=>threshold_selected_cap_uniform 1 S ⟨X.1.le,X.2⟩) 0 1
  rw [threshold_slope_is_true_integral]
  unfold Jost.inner
  apply complex_interval_im_zero I
  intro y Y
  obtain ⟨F,_⟩:=optical_partner_nonnegative ⟨Y.1.le,Y.2⟩
  simp [driving,trim,Y,w,phase,F,mul_im,threshold_static_solution_real ⟨Y.1.le,Y.2⟩]

theorem actual_threshold_reactive_real_positive:
    let r:=thresholdUVField 1 0/(thresholdUVField 1 0+thresholdUVSlope 1 0)
    r.im=0∧0<r.re∧r.re≤1:=by
  let z:=thresholdUVField 1 0
  let d:=thresholdUVSlope 1 0
  have zi:z.im=0:=threshold_static_solution_real (by norm_num)
  have di:d.im=0:=threshold_static_UV_slope_real
  have zp:0<z.re:=lt_of_lt_of_le (by norm_num) (threshold_static_solution_ge_one (by norm_num))
  have dp:0≤d.re:=threshold_static_UV_slope_nonnegative
  have Z:z=(z.re:ℂ):=by apply Complex.ext <;>simp [zi]
  have D:d=(d.re:ℂ):=by apply Complex.ext <;>simp [di]
  have E:z/(z+d)=((z.re/(z.re+d.re):ℝ):ℂ):=by
    calc
      _ = (z.re:ℂ)/((z.re:ℂ)+(d.re:ℂ)):=by rw [←Z,←D]
      _ = _:=by push_cast;rfl
  change (z/(z+d)).im=0∧0<(z/(z+d)).re∧(z/(z+d)).re≤1
  rw [E]
  simp only [ofReal_im,ofReal_re,true_and]
  exact ⟨div_pos zp (add_pos_of_pos_of_nonneg zp dp),div_le_one₀ (add_pos_of_pos_of_nonneg zp dp) |>.mpr (le_add_of_nonneg_right dp)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
