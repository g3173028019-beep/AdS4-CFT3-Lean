import AdS4CFT3.DistantDiskFLMScalarUVBranch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# True subleading alternate-quantization boundary condition

For 1/2<Δ<3/2 the independent radial mode decays as
s^{-(3-Δ)}, faster than the chosen s^{-Δ} branch. The exact
Gauss kernel has corrections of order s^{-Δ-2}; since
Δ+2>3-Δ, their shadow-scaled remainder tends to zero. This
derives the absence of the unwanted shadow mode, including
its first derivative, rather than imposing ordinary-branch
leading behavior on the alternate solution.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

theorem hyper_difference_quotient {d : ℝ} (D : 1/2<d):
    Tendsto (fun s:ℝ=>(hyperSeries d 0 (invariantArgument s)-1)/invariantArgument s)
      atTop (𝓝 (hyperSeries d 1 0)) := by
  have H:=hyper_derivative D 0 (by norm_num : |(0:ℝ)|<1)
  have V:=H.tendsto_slope_zero_right
  have A:Tendsto invariantArgument atTop (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨argument_tends_zero,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with s S
    exact inverse_argument_pos S
  have L:=V.comp A
  apply L.congr
  intro s
  simp only [Function.comp_apply,zero_add,smul_eq_mul,hyper_at_zero,div_eq_mul_inv]
  ring

theorem shadow_scaled_value_remainder {d L : ℝ} (D : 1/2<d):
    Tendsto (fun s:ℝ=>s^(3-d)*(normalizedGreen d L s-greenNormalization d L*s^(-d)))
      atTop (𝓝 0) := by
  have P:Tendsto (fun s:ℝ=>s^(1-2*d)) atTop (𝓝 0):=by
    simpa only [show -(2*d-1)=1-2*d by ring] using tendsto_rpow_neg_atTop (show 0<2*d-1 by linarith only [D])
  have J:=((P.mul (hyper_difference_quotient D)).const_mul (greenNormalization d L))
  rw [zero_mul,mul_zero] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s S
  have B:0<s:=by linarith only [S]
  have E:s^(3-d)*s^(-d)=s^(1-2*d)*s^2:=by
    rw [←rpow_add B,←rpow_two,←rpow_add B];congr 1;ring
  unfold normalizedGreen invariantGreen monomialSeries
  change greenNormalization d L*(s^(1-2*d)*((hyperSeries d 0 (invariantArgument s)-1)/invariantArgument s))=
    s^(3-d)*(greenNormalization d L*(s^(-d)*hyperSeries d 0 (invariantArgument s))-greenNormalization d L*s^(-d))
  rw [show s^(3-d)*(greenNormalization d L*(s^(-d)*hyperSeries d 0 (invariantArgument s))-greenNormalization d L*s^(-d))=
    greenNormalization d L*(s^(3-d)*s^(-d))*(hyperSeries d 0 (invariantArgument s)-1) by ring,E]
  unfold invariantArgument;field_simp [B.ne'] <;>ring

theorem shadow_scaled_derivative_remainder {d L : ℝ} (D : 1/2<d):
    Tendsto (fun s:ℝ=>s^(4-d)*(deriv (normalizedGreen d L) s+
      d*greenNormalization d L*s^(-d-1))) atTop (𝓝 0) := by
  have P:Tendsto (fun s:ℝ=>s^(1-2*d)) atTop (𝓝 0):=by
    simpa only [show -(2*d-1)=1-2*d by ring] using tendsto_rpow_neg_atTop (show 0<2*d-1 by linarith only [D])
  have A:=(hyper_derivative D 1 (by norm_num : |(0:ℝ)|<1)).continuousAt.tendsto.comp argument_tends_zero
  have B:=((hyper_difference_quotient D).const_mul (-d)).sub (A.const_mul 2)
  have J:=(P.mul B).const_mul (greenNormalization d L)
  rw [zero_mul,mul_zero] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s S
  have X:0<s:=by linarith only [S]
  have E:s^(4-d)*s^(-d-1)=s^(1-2*d)*s^2:=by
    rw [←rpow_add X,←rpow_two,←rpow_add X];congr 1;ring
  have F:s^(4-d)*s^(-d-3)=s^(1-2*d):=by rw [←rpow_add X];congr 1;ring
  rw [((normalized_green_jets D).value s S).deriv]
  simp only [Function.comp_apply,invariantGreenD,monomialSeries]
  calc
    _=greenNormalization d L*(s^(1-2*d)*(-d*((hyperSeries d 0 (invariantArgument s)-1)/invariantArgument s)-
        2*hyperSeries d 1 (invariantArgument s))):=by ring
    _=s^(4-d)*(greenNormalization d L*(-d*(s^(-d-1)*hyperSeries d 0 (invariantArgument s))-
          2*(s^(-d-3)*hyperSeries d 1 (invariantArgument s)))+d*greenNormalization d L*s^(-d-1)):=by
      rw [show s^(4-d)*(greenNormalization d L*(-d*(s^(-d-1)*hyperSeries d 0 (invariantArgument s))-
          2*(s^(-d-3)*hyperSeries d 1 (invariantArgument s)))+d*greenNormalization d L*s^(-d-1))=
          greenNormalization d L*(-d*(s^(4-d)*s^(-d-1))*(hyperSeries d 0 (invariantArgument s)-1)-
          2*(s^(4-d)*s^(-d-3))*hyperSeries d 1 (invariantArgument s)) by ring,E,F]
      unfold invariantArgument;field_simp [X.ne'] <;>ring

#print axioms shadow_scaled_value_remainder
#print axioms shadow_scaled_derivative_remainder
end AdS4CFT3.DistantDiskFLM.ScalarGreen
