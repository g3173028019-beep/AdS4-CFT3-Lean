import AdS4CFT3.DistantDiskFLMScalarNormalizedGreen
import AdS4CFT3.DistantDiskFLMScalarDerivativePole

/-!
# The actual outgoing Euclidean AdS₄ small-sphere scalar flux

The invariant coordinate is s=cosh ρ. For the H₄ radial metric
L²(dρ²+sinh²ρ dΩ₃²), the outward integral of the proper normal
derivative of a radial G is 2π²L²(s²-1)²G'(s). From the exact
Gauss derivative pole this tends to -1 for every Δ>1/2.
The radius-independent unit coefficient agrees with the
fundamental-solution convention (-□+m²)G=δ. The radial sphere
area formula is standard geometry; extension to arbitrary test
functions in curved-spacetime distribution theory is not claimed.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

theorem invariant_derivative_pole {d : ℝ} (D : 1/2<d):
    Tendsto (fun s:ℝ=>(s-1)^2*invariantGreenD d s)
      (𝓝[>] (1:ℝ)) (𝓝 (-poleAmplitude d/2)) := by
  have H:=(exact_hypergeometric_derivative_pole D).comp argument_tends_to_pole
  have A:ContinuousAt (fun s:ℝ=> -d*(s-1)/s) 1:=by fun_prop (disch:=norm_num)
  have A0:=A.continuousWithinAt.tendsto (s:=Ioi (1:ℝ))
  norm_num at A0
  have J:=A0.mul (unnormalized_green_pole D)
  rw [zero_mul] at J
  have B:ContinuousAt (fun s:ℝ=>-2*s^(-d-3)*(s^2/(s+1))^2) 1:=by
    apply (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl (by norm_num)))).mul
    fun_prop (disch:=norm_num)
  have B0:=B.continuousWithinAt.tendsto (s:=Ioi (1:ℝ))
  change Tendsto (fun s:ℝ=>-2*s^(-d-3)*(s^2/(s+1))^2) _ (𝓝 ((-2:ℝ)*(1:ℝ)^(-d-3)*(1^2/(1+1))^2)) at B0
  rw [show (-2:ℝ)*(1:ℝ)^(-d-3)*(1^2/(1+1))^2= -1/2 by norm_num] at B0
  have K:=B0.mul H
  have E: (-1/2:ℝ)*poleAmplitude d= -poleAmplitude d/2:=by ring
  rw [E] at K
  have V:=J.add K;rw [zero_add] at V
  apply V.congr'
  filter_upwards [self_mem_nhdsWithin] with s (S:1<s)
  have P:0<s:=by linarith
  have Q:s+1≠0:=by linarith
  simp only [Function.comp_apply,invariantGreen,invariantGreenD,monomialSeries,invariantArgument]
  rw [Real.rpow_sub_one P.ne' (-d)]
  field_simp [P.ne',Q] <;>ring

theorem actual_normalized_derivative_pole {d L : ℝ} (D : 1/2<d) (P : 0<L):
    Tendsto (fun s:ℝ=>(s-1)^2*deriv (normalizedGreen d L) s)
      (𝓝[>] (1:ℝ)) (𝓝 (-1/(8*π^2*L^2))) := by
  have A:=pole_amplitude_pos D
  have H:=(invariant_derivative_pole D).const_mul (greenNormalization d L)
  have E:greenNormalization d L*(-poleAmplitude d/2)= -1/(8*π^2*L^2):=by
    unfold greenNormalization;field_simp [pi_ne_zero,P.ne',A.ne'] <;>ring
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with s (S:1<s)
  rw [((normalized_green_jets (L:=L) D).value s S).deriv]
  ring

def outwardGreenFlux (d L s : ℝ) := 2*π^2*L^2*(s^2-1)^2*deriv (normalizedGreen d L) s

theorem exact_outgoing_small_sphere_flux {d L : ℝ} (D : 1/2<d) (P : 0<L):
    Tendsto (outwardGreenFlux d L) (𝓝[>] (1:ℝ)) (𝓝 (-1)) := by
  have C: Continuous (fun s:ℝ=>2*π^2*L^2*(s+1)^2):=by fun_prop
  have H:=C.continuousAt.continuousWithinAt.tendsto (x:=1) (s:=Ioi (1:ℝ))
  have J:=H.mul (actual_normalized_derivative_pole D P)
  have E: (2*π^2*L^2*((1:ℝ)+1)^2)*(-1/(8*π^2*L^2))= -1:=by
    field_simp [pi_ne_zero,P.ne'] <;>ring
  rw [E] at J
  apply J.congr
  intro s;unfold outwardGreenFlux;ring

#print axioms exact_outgoing_small_sphere_flux
end AdS4CFT3.DistantDiskFLM.ScalarGreen
