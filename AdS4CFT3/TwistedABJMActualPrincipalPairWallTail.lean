import AdS4CFT3.TwistedABJMActualPrincipalJointPairPotential
import AdS4CFT3.TwistedABJMActualPrincipalRadialRealTail
/-! # Uniform genuine angular pair-potential difference at the physical radial tails

The actual rectangle identity changes the angular origin at
fixed radial separation by the integral of the original
real logarithmic matter force. Away from the finite radial
core the force decays exponentially uniformly in the entire
strict physical principal strip. The bound therefore remains
uniform even if allowed angles approach their divisor walls
at arbitrary rank. No uniform angle gap, density or contour
limit is presumed. This applies to split chemical angles,
not only the equal-angle vacuum. -/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set MeasureTheory intervalIntegral

theorem actual_principal_pair_zero_angle(θ:Fin 4→ℝ)(t:ℝ):
    actualPrincipalJointPairPotential θ t 0=actualFixedAngleRadialPrimitive θ 0 0 t:=by
  simp [actualPrincipalJointPairPotential]

theorem actual_principal_pair_angle_difference_exact(θ:Fin 4→ℝ)(t α:ℝ)
    (Z:(0:ℝ)∈actualPrincipalAllowedAngles θ)(A:α∈actualPrincipalAllowedAngles θ):
    actualPrincipalJointPairPotential θ t α-actualPrincipalJointPairPotential θ t 0=
      -(∫u in (0:ℝ)..α,actualPrincipalRealMatter θ t u)/(2*Real.pi):=by
  rw [actual_principal_joint_pair_alternate θ t α Z A,actual_principal_pair_zero_angle]
  ring

theorem actual_principal_pair_angle_tail_real_bound(θ:Fin 4→ℝ)(t α:ℝ)
    (A:α∈actualPrincipalAllowedAngles θ)(T:Real.exp (-|t|)≤1/2):
    |actualPrincipalRealMatter θ t α|≤6*Real.exp (-|t|):=by
  let s:=actualFixedAngleLogPoint α t
  have E:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have S:actualPrincipalEdgeStrip θ s:=(actual_allowed_angle_strip θ t α).mpr A
  change |(actualPrincipalLogEdge θ s).re|≤_
  by_cases P:0≤t
  · rw [abs_of_nonneg P] at T ⊢
    exact (actual_principal_matter_large_radial_real θ s S (by rwa [E])).trans_eq (by rw [E])
  · have N:t≤0:=(lt_of_not_ge P).le
    rw [abs_of_nonpos N,neg_neg] at T ⊢
    exact (actual_principal_matter_small_radial_real θ s (by rwa [E])).trans_eq (by rw [E])

theorem actual_principal_pair_angle_difference_tail(θ:Fin 4→ℝ)(t α:ℝ)
    (Z:(0:ℝ)∈actualPrincipalAllowedAngles θ)(A:α∈actualPrincipalAllowedAngles θ)
    (T:Real.exp (-|t|)≤1/2):
    |actualPrincipalJointPairPotential θ t α-actualPrincipalJointPairPotential θ t 0|≤
      (3*|α|/Real.pi)*Real.exp (-|t|):=by
  have B(u:ℝ)(h:u∈uIcc (0:ℝ) α):‖actualPrincipalRealMatter θ t u‖≤6*Real.exp (-|t|):=
    actual_principal_pair_angle_tail_real_bound θ t u (actual_principal_allowed_angle_uIcc θ Z A h) T
  have J:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=actualPrincipalRealMatter θ t) (a:=0) (b:=α)
    (C:=6*Real.exp (-|t|)) (fun u hu=>B u (uIoc_subset_uIcc hu))
  rw [Real.norm_eq_abs,sub_zero] at J
  rw [actual_principal_pair_angle_difference_exact θ t α Z A,abs_div,abs_neg,
    abs_of_pos (show 0<2*Real.pi by positivity)]
  apply (div_le_iff₀ (show 0<2*Real.pi by positivity)).mpr
  calc
    _≤6*Real.exp (-|t|)*|α|:=by linarith
    _=(3*|α|/Real.pi)*Real.exp (-|t|)*(2*Real.pi):=by field_simp [Real.pi_ne_zero];ring

theorem actual_principal_allowed_angle_abs_bound(θ:Fin 4→ℝ)(α:ℝ)
    (H:∀a,0<θ a∧θ a<Real.pi)(A:α∈actualPrincipalAllowedAngles θ):
    |α|<Real.pi:=by
  have E:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0):=
    (actual_allowed_angle_strip θ 0 α).mpr A
  have I:(actualFixedAngleLogPoint α 0).im=α:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  unfold actualPrincipalEdgeStrip at E
  rw [I] at E
  exact abs_lt.mpr ⟨by linarith [E.1.2,(H 0).1],by linarith [E.1.1,(H 0).2]⟩

theorem actual_principal_pair_angle_difference_uniform_tail(θ:Fin 4→ℝ)(t α:ℝ)
    (H:∀a,0<θ a∧θ a<Real.pi)
    (Z:(0:ℝ)∈actualPrincipalAllowedAngles θ)(A:α∈actualPrincipalAllowedAngles θ)
    (T:Real.exp (-|t|)≤1/2):
    |actualPrincipalJointPairPotential θ t α-actualPrincipalJointPairPotential θ t 0|≤3*Real.exp (-|t|):=by
  have B:=actual_principal_pair_angle_difference_tail θ t α Z A T
  apply B.trans
  have C:3*|α|/Real.pi≤3:=(div_le_iff₀ Real.pi_pos).mpr (by linarith [actual_principal_allowed_angle_abs_bound θ α H A])
  exact mul_le_mul_of_nonneg_right C (Real.exp_pos _).le

#print axioms actual_principal_pair_angle_difference_uniform_tail
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
