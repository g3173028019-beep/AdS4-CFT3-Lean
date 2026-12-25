import AdS4CFT3.DistantDiskFLMScalarNormalizedGreen

/-!
# Actual free scalar Green positivity and conformal-boundary decay

For every Δ>1/2 all real Gauss coefficients and their derivative
jets are positive. The normalized physical Euclidean Green kernel
decreases strictly with invariant distance. Its exact boundary
leading coefficient and that of its first derivative identify
the chosen bulk quantization, not only the local unit source.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

theorem series_jet_pos {d : ℝ} (D : 1/2<d) (j n : ℕ):
    0<seriesJet d j n := by
  induction j generalizing n with
  | zero=>exact coefficient_pos D n
  | succ j H=>
    unfold seriesJet; exact mul_pos (by positivity) (H _)

theorem hyper_series_positive {d w : ℝ} (D : 1/2<d) (P : 0≤w) (W : w<1) (j : ℕ) :
    0<hyperSeries d j w := by
  have S:=series_summable D j (by rwa [abs_of_nonneg P])
  have N (n : ℕ):0≤seriesJet d j n*w^n:=mul_nonneg (series_jet_pos D j n).le (pow_nonneg P _)
  have H:seriesJet d j 0*w^0≤hyperSeries d j w:=
    S.le_tsum 0 (fun n _=>N n)
  exact (by simpa only [pow_zero,mul_one] using series_jet_pos D j 0 : 0<seriesJet d j 0*w^0).trans_le H

theorem inverse_argument_pos {s : ℝ} (S : 1<s) : 0 < invariantArgument s:=by
  unfold invariantArgument
  have P:0<s:=by linarith only [S]
  positivity

theorem invariant_green_positive {d s : ℝ} (D : 1/2<d) (S : 1<s):
    0 < invariantGreen d s := by
  have P:0<s:=by linarith only [S]
  unfold invariantGreen monomialSeries
  exact mul_pos (rpow_pos_of_pos P _) (hyper_series_positive D (inverse_argument_pos S).le
    (abs_lt.mp (inverse_argument_mem S)).2 0)

theorem invariant_slope_negative {d s : ℝ} (D : 1/2<d) (S : 1<s):
    invariantGreenD d s<0 := by
  have P:0<s:=by linarith only [S]
  have U:=hyper_series_positive D (inverse_argument_pos S).le (abs_lt.mp (inverse_argument_mem S)).2 0
  have V:=hyper_series_positive D (inverse_argument_pos S).le (abs_lt.mp (inverse_argument_mem S)).2 1
  have A:0<d:=by linarith only [D]
  unfold invariantGreenD monomialSeries
  have E:=mul_pos (mul_pos A (rpow_pos_of_pos P (-d-1))) U
  have F:=mul_pos (rpow_pos_of_pos P (-d-3)) V
  nlinarith only [E,F]

theorem positive_actual_green {d L s : ℝ} (D : 1/2<d) (P : 0<L) (S : 1<s):
    0<normalizedGreen d L s := mul_pos (normalized_constant_pos D P) (invariant_green_positive D S)

theorem normalized_green_strictly_decreases {d L : ℝ} (D : 1/2<d) (P : 0<L):
    StrictAntiOn (normalizedGreen d L) (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · intro s S;exact ((normalized_green_jets D).value s S).continuousAt.continuousWithinAt
  · intro s S;rw [interior_Ioi] at S
    rw [((normalized_green_jets D).value s S).deriv]
    exact mul_neg_of_pos_of_neg (normalized_constant_pos D P) (invariant_slope_negative D S)

theorem argument_tends_zero :
    Tendsto invariantArgument atTop (𝓝 0) := by
  have H:=(tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  change Tendsto (fun s:ℝ=>1/s^2) atTop (𝓝 0)
  simpa only [zero_pow two_ne_zero,inv_pow,one_div] using H

theorem actual_uv_boundary_coefficient {d L : ℝ} (D : 1/2<d):
    Tendsto (fun s:ℝ=>s^d*normalizedGreen d L s) atTop (𝓝 (greenNormalization d L)) := by
  have H:=(hyper_derivative D 0 (by norm_num : |(0:ℝ)|<1)).continuousAt.tendsto.comp argument_tends_zero
  rw [hyper_at_zero] at H
  have V:=H.const_mul (greenNormalization d L);rw [mul_one] at V
  apply V.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s S
  have P:0<s:=by linarith only [S]
  unfold normalizedGreen invariantGreen monomialSeries
  change greenNormalization d L*hyperSeries d 0 (invariantArgument s)=
    s^d*(greenNormalization d L*(s^(-d)*hyperSeries d 0 (invariantArgument s)))
  rw [show s^d*(greenNormalization d L*(s^(-d)*hyperSeries d 0 (invariantArgument s)))=
      greenNormalization d L*(s^d*s^(-d))*hyperSeries d 0 (invariantArgument s) by ring,
      ←rpow_add P,add_neg_cancel,rpow_zero,mul_one]

theorem actual_uv_boundary_slope_coefficient {d L : ℝ} (D : 1/2<d):
    Tendsto (fun s:ℝ=>s^(d+1)*deriv (normalizedGreen d L) s) atTop
      (𝓝 (-d*greenNormalization d L)) := by
  have H0:=(hyper_derivative D 0 (by norm_num : |(0:ℝ)|<1)).continuousAt.tendsto.comp argument_tends_zero
  rw [hyper_at_zero] at H0
  have H1:=(hyper_derivative D 1 (by norm_num : |(0:ℝ)|<1)).continuousAt.tendsto.comp argument_tends_zero
  have J:=(H0.const_mul (-d)).sub ((argument_tends_zero.mul H1).const_mul 2)
  rw [mul_one,zero_mul,mul_zero,sub_zero] at J
  have V:=J.const_mul (greenNormalization d L)
  rw [show greenNormalization d L*(-d)= -d*greenNormalization d L by ring] at V
  apply V.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s S
  have P:0<s:=by linarith only [S]
  rw [((normalized_green_jets D).value s S).deriv]
  simp only [Function.comp_apply,invariantGreenD,monomialSeries]
  have E:s^(d+1)*s^(-d-1)=1:=by rw [←rpow_add P,show d+1+(-d-1)=0 by ring,rpow_zero]
  have F:s^(d+1)*s^(-d-3)=invariantArgument s:=by
    rw [←rpow_add P,show d+1+(-d-3)= -2 by ring,rpow_neg P.le,rpow_two,←one_div]
    rfl
  calc
    _=greenNormalization d L*(-d*hyperSeries d 0 (invariantArgument s)-
        2*invariantArgument s*hyperSeries d 1 (invariantArgument s)):=by ring
    _=s^(d+1)*(greenNormalization d L*(-d*(s^(-d-1)*hyperSeries d 0 (invariantArgument s))-
        2*(s^(-d-3)*hyperSeries d 1 (invariantArgument s)))):=by
      rw [show s^(d+1)*(greenNormalization d L*(-d*(s^(-d-1)*hyperSeries d 0 (invariantArgument s))-
        2*(s^(-d-3)*hyperSeries d 1 (invariantArgument s))))=
        greenNormalization d L*(-d*(s^(d+1)*s^(-d-1))*hyperSeries d 0 (invariantArgument s)-
        2*(s^(d+1)*s^(-d-3))*hyperSeries d 1 (invariantArgument s)) by ring,E,F,mul_one]

#print axioms actual_uv_boundary_slope_coefficient
#print axioms normalized_green_strictly_decreases
end AdS4CFT3.DistantDiskFLM.ScalarGreen
