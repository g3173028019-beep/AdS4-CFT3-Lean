import AdS4CFT3.AnnularRTFirstVariation
import AdS4CFT3.AnnularRTEnvelopeEnds

/-!
# Annular Hamilton–Jacobi law and stationary points of the support envelope

Integrating the finite boundary current proves dF=q dW for the actual
regularized half area and measured half width. Therefore the supporting
action at prescribed w is stationary as a function of waist precisely
when the exact catenoid realizes that boundary modulus. The proof never
uses a guessed sign or number of zeros of W'.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem endpoint_variation_vanishes (a : ℝ) : endpointVariation a 0=0 ∧ endpointVariation a (π/2)=0 := by
  simp [endpointVariation]

theorem waist_action_first_law {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    deriv finiteHalfArea a=waistCharge a*deriv halfWidth a := by
  have O : (0:ℝ)≤π/2 := by positivity
  have C (F : ℝ→ℝ→ℝ) (J : WaistRegular F) : Continuous (paramSlope F a) := by
    apply continuous_iff_continuousAt.mpr; intro y
    exact (waist_partial_cont J A y).comp (continuousAt_const.prodMk continuousAt_id)
  have f := (C _ finite_surface_regular).intervalIntegrable 0 (π/2) (μ:=volume)
  have w := (C _ waist_speed_regular).intervalIntegrable 0 (π/2) (μ:=volume)
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le O (endpoint_current_cont A).continuousOn
    (fun s S=>first_variation_current A S) (f.sub (w.const_mul (waistCharge a)))
  rw [intervalIntegral.integral_sub f (w.const_mul _),intervalIntegral.integral_const_mul,
    (endpoint_variation_vanishes a).1,(endpoint_variation_vanishes a).2] at I
  rw [(action_waist_derivative A).deriv,(width_waist_derivative A).deriv]; linarith

theorem support_action_d {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (w : ℝ) :
    HasDerivAt (supportingAction w) (chargeRate a*(w-halfWidth a)) a := by
  have f := (action_waist_derivative A).differentiableAt.hasDerivAt
  have h := (width_waist_derivative A).differentiableAt.hasDerivAt
  apply (f.fun_add ((waist_charge_d A).fun_mul (h.const_sub w))).congr_deriv
  rw [waist_action_first_law A]; ring

theorem stationary_support_iff {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (w : ℝ) :
    deriv (supportingAction w) a=0 ↔ halfWidth a=w := by
  rw [(support_action_d A w).deriv,mul_eq_zero,or_iff_right (charge_falls A).ne,sub_eq_zero,eq_comm]

theorem support_strictly_descending {a w : ℝ} (A : a∈Ioo (0:ℝ) 1) (small : halfWidth a<w) :
    deriv (supportingAction w) a<0 := by
  rw [(support_action_d A w).deriv]; exact mul_neg_of_neg_of_pos (charge_falls A) (sub_pos.mpr small)

theorem support_strictly_ascending {a w : ℝ} (A : a∈Ioo (0:ℝ) 1) (large : w<halfWidth a) :
    0<deriv (supportingAction w) a := by
  rw [(support_action_d A w).deriv]; exact mul_pos_of_neg_of_neg (charge_falls A) (sub_neg.mpr large)

theorem support_continuous_deep (w : ℝ) :
    Tendsto (supportingAction w) (𝓝[<] (1:ℝ)) (𝓝 (supportingAction w 1)) := by
  have W := halfWidth_cont.continuousWithinAt (x:=1) (show (1:ℝ)∈Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  have N0 : ∀ᶠ a in 𝓝[<] (1:ℝ),a∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have N : ∀ᶠ a in 𝓝[<] (1:ℝ),a∈Icc (0:ℝ) 1 := N0.mono (fun _ h=>Ioo_subset_Icc_self h)
  have Hw : Tendsto halfWidth (𝓝[<] (1:ℝ)) (𝓝 (halfWidth 1)) :=
    W.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr N))
  have hc : ContinuousAt waistCharge (1:ℝ) :=
    (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousAt.div (continuousAt_id.pow 2) (by norm_num)
  rw [supporting_deep]
  have Z : Tendsto (fun _:ℝ=>w) (𝓝[<] (1:ℝ)) (𝓝 w) := tendsto_const_nhds
  have R := deep_action_limit.add ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).mul (Z.sub Hw))
  simp only [charge_zero_at_deep,zero_mul,add_zero] at R; exact R

#print axioms waist_action_first_law
#print axioms stationary_support_iff
end AdS4CFT3.AnnularRT
