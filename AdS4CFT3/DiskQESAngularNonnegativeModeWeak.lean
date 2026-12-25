import AdS4CFT3.DiskQESAngularZeroModeProjection

/-!
# Actual weak cancellation for arbitrary nonnegative incoming modes

The zero mode has the true natural-center-current radial inverse.
Its weak pairing against an arbitrary physical radial response
has vanishing boundary work, with potentially nonzero center
height. Together with the exact 2π radial projection, positive
mode Green identities and full-circle orthogonality, every
nonnegative incoming/test pair obeys the true weak affine
entropy force cancellation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_zero_mode_radial_weak {j f v : ℝ→ℝ} (J : InteriorSource j)
    (S : MixedPhysicalModeResponse 0 f v)
    (I : IntervalIntegrable (modeWeakPair 0 (displacement j) v) volume 0 1):
    (∫t in (0:ℝ)..1,modeWeakPair 0 (displacement j) v t)+
      (∫t in (0:ℝ)..1,j t*v t)=0 := by
  let c:=fun t=> -tailSource j t
  have C:Continuous c:=continuous_iff_continuousAt.mpr fun t=>(tail_d J.continuous t).continuousAt.neg
  have U:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  have A:=U.mul (physical_mode_height_rim S);rw [mul_zero] at A
  have F:c 1=0:=by unfold c tailSource;simp
  have V:=C.continuousAt.continuousWithinAt.tendsto (x:=(1:ℝ)) (s:=Iio (1:ℝ))
  rw [F] at V
  have B:=V.mul (endpoint_closed_axis_limit S.heightCont);rw [zero_mul] at B
  have D (t:ℝ) (T:t∈Ioo (0:ℝ) 1):HasDerivAt (fun x=>c x*v x)
      (modeWeakPair 0 (displacement j) v t+j t*v t) t := by
    have L:HasDerivAt c (j t) t:=by unfold c;simpa only [zero_sub,neg_neg] using (tail_d J.continuous t).const_sub 0
    apply (L.fun_mul (S.equation.jets t T).1.hasDerivAt).congr_deriv
    unfold modeWeakPair c
    rw [(displacement_d J.continuous t).deriv,radial_current T.1]
    push_cast;ring
  have Q:IntervalIntegrable (fun t=>j t*v t) volume 0 1:=
    (J.continuous.continuousOn.mul S.heightCont).intervalIntegrable_of_Icc zero_le_one
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (0:ℝ)<1) D (I.add Q) A B
  rwa [intervalIntegral.integral_add I Q,sub_zero] at H

theorem actual_zero_mode_weak_cancellation {m : ℕ} {j f v : ℝ→ℝ}
    (J : InteriorSource j) (S : MixedPhysicalModeResponse m f v):
    (∫x,modalMeasuredCross 0 m (displacement j) v x ∂diskMeasure)+
      (∫x,modalSourcePair 0 m j v x ∂diskMeasure)=0 := by
  have I:=physical_modal_cross_integrable (radial_compact_leading_physical J) S
  have C:=incoming_modal_source_pair_integrable 0 m J S
  by_cases E:m=0
  · subst m
    have R:=zero_modal_cross_integrable _ v I
    rw [zero_modal_cross_projection _ v I,zero_modal_source_projection j v C,←mul_add,
      actual_zero_mode_radial_weak J S R,mul_zero]
  · rw [zero_modal_cross_unmatched E _ v I,zero_modal_source_unmatched E j v C,zero_add]

theorem nonnegative_mode_weak_cancellation (n : ℕ) {m : ℕ} {j f v : ℝ→ℝ}
    (J : InteriorSource j) (S : MixedPhysicalModeResponse m f v):
    (∫x,modalMeasuredCross n m (nonnegativeLeadingResponse n j) v x ∂diskMeasure)+
      (∫x,modalSourcePair n m j v x ∂diskMeasure)=0 := by
  by_cases E:n=0
  · subst n;simpa [nonnegativeLeadingResponse] using actual_zero_mode_weak_cancellation J S
  · simpa [nonnegativeLeadingResponse,E] using positive_modal_pair_weak_cancellation (Nat.pos_of_ne_zero E) J S

#print axioms actual_zero_mode_radial_weak
#print axioms nonnegative_mode_weak_cancellation
end AdS4CFT3.DiskQES.Angular
