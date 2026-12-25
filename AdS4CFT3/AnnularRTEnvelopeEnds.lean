import AdS4CFT3.AnnularRTThinLimits
import AdS4CFT3.AnnularRTHemisphereBarrier

/-!
# The deep-waist endpoint of the charged area envelope

At unit polar sine the regularized profile tends to the two hemisphere
endpoints. The finite-action density still has an integrable uniform
majorant even though the slope chart ceases to be regular. At the
opposite endpoint any fixed positive boundary gap costs more than a
uniform finite amount. These estimates prevent escaping minimizers in
the stationary-branch comparison.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def supportingAction (w a : ℝ) := finiteHalfArea a+waistCharge a*(w-halfWidth a)

theorem normalized_deep {s : ℝ} (S : s∈Icc (0:ℝ) (π/2)) : normalizedFinite 1 s= -capWeight s := by
  have E : gapA 1 s=cos s^2 := by unfold gapA; linarith only [sin_sq_add_cos_sq s]
  rw [normalizedFinite,E,sqrt_sq_eq_abs,abs_of_nonneg (quarter_cos S)]
  simp only [gapB,ang,one_pow,sub_self,zero_mul,add_zero,sqrt_one,one_mul,capWeight,neg_div]
  rw [add_comm (cos s) 1]

theorem normalized_deep_cont (s : ℝ) : ContinuousAt (fun a=>normalizedFinite a s) 1 := by
  have ca : Continuous ang := continuous_const.sub (continuous_id.pow 2)
  have g : Continuous (fun a:ℝ=>gapA a s) := continuous_const.sub ((continuous_id.pow 2).mul continuous_const)
  have b : Continuous (fun a:ℝ=>gapB a s) := continuous_const.add (ca.mul continuous_const)
  have bp : 0<gapB 1 s := by simp [gapB,ang]
  have d := mul_pos (sqrt_pos.mpr bp) (add_pos_of_nonneg_of_pos (sqrt_nonneg (gapA 1 s)) (sqrt_pos.mpr bp))
  exact continuousAt_const.div (b.sqrt.mul (g.sqrt.add b.sqrt)).continuousAt d.ne'

theorem hemisphere_endpoint_action : finiteHalfArea 1= -1 := by
  have O : (0:ℝ)≤π/2 := by positivity
  have H : (∫s in 0..π/2,finiteSurface 1 s)=∫s in 0..π/2,-capWeight s := by
    apply intervalIntegral.integral_congr; intro s S
    rw [uIcc_of_le O] at S
    simpa only [←area_normalization (by norm_num : (1:ℝ)≠0),one_mul] using normalized_deep S
  rw [intervalIntegral.integral_neg,hemisphere_weight_integral] at H; exact H

theorem deep_action_limit : Tendsto finiteHalfArea (𝓝[<] (1:ℝ)) (𝓝 (-1)) := by
  have N : ∀ᶠ a in 𝓝[<] (1:ℝ),a∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have H := on_quarter_integral_limit (F:=normalizedFinite) (f:=fun s=> -capWeight s)
    (Eventually.of_forall (fun a=>by unfold normalizedFinite gapA gapB; fun_prop))
    (N.mono (fun _ A s _=>normalizedFinite_bound (Ioo_subset_Icc_self A) s))
    (fun s S=>by
      have Q : Tendsto (fun a=>normalizedFinite a s) (𝓝[<] (1:ℝ)) (𝓝 (normalizedFinite 1 s)) :=
        (normalized_deep_cont s).tendsto.mono_left nhdsWithin_le_nhds
      rwa [normalized_deep (Ioo_subset_Icc_self S)] at Q)
  rw [intervalIntegral.integral_neg,hemisphere_weight_integral] at H
  have idlim : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 (1:ℝ)) := nhdsWithin_le_nhds
  have J := H.div idlim one_ne_zero
  rw [div_one] at J
  apply J.congr'; filter_upwards [N] with a A
  change (∫s in 0..π/2,normalizedFinite a s)/a=finiteHalfArea a
  simp_rw [←area_normalization A.1.ne',intervalIntegral.integral_const_mul]
  unfold finiteHalfArea; field_simp [A.1.ne']

theorem charge_zero_at_deep : waistCharge 1=0 := by simp [waistCharge,ang]
theorem supporting_deep (w : ℝ) : supportingAction w 1= -1 := by
  simp [supportingAction,hemisphere_endpoint_action,charge_zero_at_deep]

theorem rising_shallow_at_fixed_width {w : ℝ} (wp : 0<w) :
    ∀ᶠ a in 𝓝[>] (0:ℝ),0≤supportingAction w a := by
  have k : 0<2+π/4 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2),Ioo_mem_nhdsGT (div_pos wp k)] with a A K
  have reg : a∈Ioo (0:ℝ) 1 := ⟨A.1,by linarith only [A.2]⟩
  have nr : (1/2:ℝ)≤sqrt (ang a) := by
    apply (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp
    rw [sq_sqrt (ang_pos reg).le]; unfold ang; nlinarith only [mul_self_le_mul_self A.1.le A.2.le]
  have dx := (lt_div_iff₀ k).mp K.2
  have gap : 2*a≤w-halfWidth a := by linarith only [dx,halfWidth_closed_bound reg]
  have Q : 0≤waistCharge a := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  have H : 1/a≤waistCharge a*(2*a) := by
    unfold waistCharge
    calc 1/a = ((1/2)/a^2)*(2*a) := by field_simp [A.1.ne']
         _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right nr (sq_nonneg _)) (by linarith only [A.1])
  unfold supportingAction; linarith only [finite_half_hemisphere_bound reg,H,mul_le_mul_of_nonneg_left gap Q]

#print axioms deep_action_limit
#print axioms rising_shallow_at_fixed_width
end AdS4CFT3.AnnularRT
