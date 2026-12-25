import AdS4CFT3.ThermalHairHomogeneousStaticAffineTailEnergy

/-!
# Forced BF transfer gives actual terminal traces and inverse-square error

The finite positive quadratic tail bound controls the
affine derivative envelope. Integrating C/r² gives a
genuine O(1/r) terminal error for both components, not
merely their boundedness. The existing normal-transfer
terminal theorem is applied to this true integrable
derivative envelope. Both terminal limits are therefore
available for the physical forced static BF matching.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Complex Polar.UniformBoundary
open scoped Topology

theorem affine_two_trace_common_normals {a C:ℝ}
    (ap:0<a) (Cp:0≤C) {f n jf jn:ℝ→ℂ}
    (F:∀r≥a,HasDerivAt f (jf r) r) (N:∀r≥a,HasDerivAt n (jn r) r)
    (B:∀r≥a,‖jf r‖≤C/r^2*(‖f r‖+‖n r‖+1)∧
      ‖jn r‖≤C/r^2*(‖f r‖+‖n r‖+1)):
    ∃H:ℝ,0≤H∧CommonNormal ({0}:Set ℂ) a (fun r _=>f r) (fun r _=>jf r) (fun r=>H/r^2)∧
      CommonNormal ({0}:Set ℂ) a (fun r _=>n r) (fun r _=>jn r) (fun r=>H/r^2):=by
  let K:=(1+Complex.normSq (f a)+Complex.normSq (n a))*Real.exp (6*C/a)
  let H:=C*(K+3)
  have Kp:0≤K:=mul_nonneg (add_nonneg (add_nonneg zero_le_one (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) (Real.exp_nonneg _)
  have Hp:0≤H:=by dsimp [H];positivity
  have state(r:ℝ)(hr:a≤r):‖f r‖+‖n r‖+1≤K+3:=by
    have q:=affine_two_trace_tail_norm_bound ap Cp F N B r hr
    change 1+Complex.normSq (f r)+Complex.normSq (n r)≤K at q
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at q
    nlinarith [sq_nonneg (‖f r‖-1),sq_nonneg (‖n r‖-1)]
  have bound(r:ℝ)(hr:a≤r):‖jf r‖≤H/r^2∧‖jn r‖≤H/r^2:=by
    have E: C/r^2*(‖f r‖+‖n r‖+1)≤H/r^2:=by
      calc
        _ ≤ C/r^2*(K+3):=mul_le_mul_of_nonneg_left (state r hr) (by positivity)
        _ = _ :=by unfold H;ring
    exact ⟨(B r hr).1.trans E,(B r hr).2.trans E⟩
  have inte:IntegrableOn (fun r:ℝ=>H/r^2) (Ioi a):=by
    have J:IntegrableOn (fun r:ℝ=>r^(-2:ℝ)) (Ioi a):=integrableOn_Ioi_rpow_of_lt (by norm_num) ap
    have JH:IntegrableOn (fun r:ℝ=>H*r^(-2:ℝ)) (Ioi a):=J.const_mul H
    apply JH.congr_fun _ measurableSet_Ioi
    intro r rr
    change H*r^(-2:ℝ)=H/r^2
    rw [Real.rpow_neg (ap.trans rr).le,Real.rpow_two]
    ring
  exact ⟨H,Hp,⟨fun _ _ r hr=>F r hr,fun _ _ r hr=>(bound r hr).1,inte⟩,
    ⟨fun _ _ r hr=>N r hr,fun _ _ r hr=>(bound r hr).2,inte⟩⟩

theorem affine_two_trace_terminal_limits {a C:ℝ}
    (ap:0<a) (Cp:0≤C) {f n jf jn:ℝ→ℂ}
    (F:∀r≥a,HasDerivAt f (jf r) r) (N:∀r≥a,HasDerivAt n (jn r) r)
    (B:∀r≥a,‖jf r‖≤C/r^2*(‖f r‖+‖n r‖+1)∧
      ‖jn r‖≤C/r^2*(‖f r‖+‖n r‖+1)):
    ∃α β:ℂ,∃H:ℝ,0≤H∧Tendsto n atTop (𝓝 α)∧Tendsto f atTop (𝓝 β)∧
      ∀r≥a,‖n r-α‖≤H/r∧‖f r-β‖≤H/r:=by
  obtain ⟨H,Hp,F',N'⟩:=affine_two_trace_common_normals ap Cp F N B
  let α:=terminal (fun r:ℝ=>fun _:ℂ=>n r) 0
  let β:=terminal (fun r:ℝ=>fun _:ℂ=>f r) 0
  have z0:(0:ℂ)∈({0}:Set ℂ):=by simp
  refine ⟨α,β,H,Hp,N'.has_limit z0,F'.has_limit z0,?_⟩
  intro r hr
  exact ⟨by simpa only [norm_sub_rev,α] using common_normal_inverse_square_error ap N' z0 hr,
    by simpa only [norm_sub_rev,β] using common_normal_inverse_square_error ap F' z0 hr⟩

#print axioms affine_two_trace_terminal_limits
end AdS4CFT3.Scalar.Thermal.Homogeneous
