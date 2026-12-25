import AdS4CFT3.ThermalMorseSlope

/-! The secondary 3/2 cusps belong intrinsically to the full, unrestricted
Gaussian determinant phase, not merely to the two newly open sheets. We
prove differentiability at the threshold, compute its actual positive
tangent in δ=θ_N−κ, and disprove twice continuous differentiability. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set
open scoped Topology ContDiff
noncomputable section

lemma full_phase_tangent_remainder {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref){N:ℕ}(N0:0<N):
    Tendsto (fun δ:ℝ=>(onsetPhase s ref N δ-onsetPhase s ref N 0-δ*thresholdTangent s N)/δ^(3/2:ℝ))
    (𝓝[>]0) (𝓝 (2*sliceAmp s N)):=by
  have A:= (secondary_threshold S U R N0).2
  have B:=smooth_tangent ((onsetBase_smooth S U N).of_le (show (2:ℕ∞ω)≤∞ by simp))
  rw[(threshold_tangent S U N0).2.deriv] at B
  have J:=A.add B;rw[add_zero] at J;apply J.congr;intro δ
  change (onsetPhase s ref N δ-onsetBase s N δ)/_+(onsetBase s N δ-onsetBase s N 0-δ*thresholdTangent s N)/_=_
  rw[onset_equal_zero S U R N0];ring

theorem full_phase_deriv {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref){N:ℕ}(N0:0<N):
    HasDerivAt (onsetPhase s ref N) (thresholdTangent s N) 0:=by
  let f:=onsetPhase s ref N;let v:=thresholdTangent s N
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr;constructor
  · have Q:=(hasDerivAt_iff_tendsto_slope_left_right.mp (threshold_tangent S U N0).2).1
    apply Q.congr';filter_upwards [onset_left S U R N0] with t T
    rw[slope_def_field,slope_def_field,←T,←onset_equal_zero S U R N0]
  · have Q:=full_phase_tangent_remainder S U R N0
    have P:Tendsto Real.sqrt (𝓝[>](0:ℝ)) (𝓝 0):=by
      simpa only[Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)
    have H:=(Q.mul P).add_const v;rw[mul_zero,zero_add] at H
    apply H.congr';filter_upwards [self_mem_nhdsWithin] with t T
    have Y:0<Real.sqrt t:=Real.sqrt_pos.mpr (show 0<t from T)
    have Z:(Real.sqrt t)^2=t:=Real.sq_sqrt (show 0<t from T).le
    change (f t-f 0-t*v)/t^(3/2:ℝ)*Real.sqrt t+v=_root_.slope f 0 t
    rw[slope_def_field,sub_zero,←sqrt_cube (show 0<t from T).le]
    generalize h:Real.sqrt t=y at *;rw[←Z];field_simp [Y.ne'] <;> ring

/-- A positive slope and a nonzero fractional correction with explicit
coefficient for the *unsubtracted* full principal-branch Gaussian phase.
No non-universal curved lower-channel background is fitted or removed. -/
theorem intrinsic_secondary_cusp {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref){N:ℕ}(N0:0<N):
    0<thresholdTangent s N ∧ HasDerivAt (onsetPhase s ref N) (thresholdTangent s N) 0 ∧
    Tendsto (fun δ:ℝ=>(onsetPhase s ref N δ-onsetPhase s ref N 0-δ*deriv (onsetPhase s ref N) 0)/δ^(3/2:ℝ))
      (𝓝[>]0) (𝓝 (2*sliceAmp s N)) ∧ ¬ContDiffAt ℝ 2 (onsetPhase s ref N) 0:=by
  have D:=full_phase_deriv S U R N0
  have Q:=full_phase_tangent_remainder S U R N0
  rw[←D.deriv] at Q
  refine ⟨(threshold_tangent S U N0).1,D,Q,?_⟩
  intro A;have Z:=tendsto_nhds_unique (smooth_tangent A) Q
  linarith [(secondary_threshold S U R N0).1]
#print axioms intrinsic_secondary_cusp
end
end AdS4CFT3.Scalar.Thermal
