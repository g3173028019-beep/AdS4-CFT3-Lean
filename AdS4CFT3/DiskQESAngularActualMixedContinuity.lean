import AdS4CFT3.DiskQESAngularActualMixedRim
import AdS4CFT3.DiskQESAngularGeneratedSourceInterior

/-!
# True continuity of the mixed cubic source profiles

Only continuous leading entropy sources are assumed. Actual
second radial jets are continuous in the physical interior, so
the two true pair energies and their differentiated jets are
continuous. The sourced leading physical current gives a
continuous derivative as well. Hence the four mixed Euler
forcing profiles are continuous throughout the physical chart.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT Renyi.Disk

theorem actual_pair_jet_continuity {n m : ℝ} (N : 1<n) (M : 1<m) {j l : ℝ→ℝ}
    (J : InteriorSource j) (L : InteriorSource l) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (actualPairR n m j l) t ∧ ContinuousAt (actualPairA n m j l) t ∧
      ContinuousAt (actualPairRJet n m j l) t ∧ ContinuousAt (actualPairAJet n m j l) t := by
  have U:=(response_deriv n J T).continuousAt
  have V:=(response_slope_actual_diff N J T).continuousAt
  have D:=second_slope_continuous_interior N J T
  have X:=(response_deriv m L T).continuousAt
  have Y:=(response_slope_actual_diff M L T).continuousAt
  have Z:=second_slope_continuous_interior M L T
  have A:ContinuousAt ang t:=by unfold ang;fun_prop
  have P:ContinuousAt (fun x:ℝ=>x) t:=continuousAt_id
  exact ⟨(A.mul V).mul Y,((U.const_mul (n*m)).mul X).div A (ang_pos T).ne',
    (((P.const_mul (-2)).mul V).mul Y).add (A.mul ((D.mul Y).add (V.mul Z))),
    ((((V.mul X).add (U.mul Y)).mul A).add (((P.const_mul 2).mul U).mul X)|>.const_mul (n*m)).div
      (A.pow 2) (pow_ne_zero _ (ang_pos T).ne')⟩

theorem actual_mixed_radial_derivatives {n m k : ℝ} (N : 1<n) (M : 1<m) (K : 1<k)
    {j l h : ℝ→ℝ} (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv (mixedMaxRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
        (response k h) (responseSlope k h)) t=
      (-(k^2*w t*response k h t+h t)*(actualPairR n m j l t-actualPairA n m j l t)-
        (radialWeight t*responseSlope k h t)*(actualPairRJet n m j l t-actualPairAJet n m j l t))/8 ∧
    deriv (mixedAltRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
        (response k h) (responseSlope k h)) t=
      (-(k^2*w t*response k h t+h t)*(actualPairR n m j l t+actualPairA n m j l t)-
        (radialWeight t*responseSlope k h t)*(actualPairRJet n m j l t+actualPairAJet n m j l t))/8 := by
  obtain ⟨A,B⟩:=actual_pair_jets N M J L T
  have P:=actual_leading_current_d K H T
  constructor
  · have X:=((P.neg.fun_mul (A.fun_sub B)).div_const 8)
    have E:mixedMaxRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
        (response k h) (responseSlope k h)=
        fun x=> -(radialWeight x*responseSlope k h x)*(actualPairR n m j l x-actualPairA n m j l x)/8:=by
      funext x;unfold mixedMaxRadial mixedPairSum actualPairR actualPairA;ring
    rw [E]
    simp only [Pi.neg_apply] at X;rw [X.deriv];ring
  · have X:=((P.neg.fun_mul (A.fun_add B)).div_const 8)
    have E:mixedAltRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
        (response k h) (responseSlope k h)=
        fun x=> -(radialWeight x*responseSlope k h x)*(actualPairR n m j l x+actualPairA n m j l x)/8:=by
      funext x;unfold mixedAltRadial mixedPairDifference actualPairR actualPairA;ring
    rw [E]
    simp only [Pi.neg_apply] at X;rw [X.deriv];ring

theorem actual_mixed_generated_continuity {n m k : ℝ} (N : 1<n) (M : 1<m) (K : 1<k)
    {j l h : ℝ→ℝ} (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h):
    ContinuousOn (actualMixedMax n m k j l h) (Ioo 0 1) ∧
    ContinuousOn (actualMixedMinus n m k j l h) (Ioo 0 1) ∧
    ContinuousOn (actualMixedAltPlus n m k j l h) (Ioo 0 1) ∧
    ContinuousOn (actualMixedAltMinus n m k j l h) (Ioo 0 1) := by
  have C (t : ℝ) (T : t∈Ioo (0:ℝ) 1):
      ContinuousAt (actualMixedMax n m k j l h) t ∧
      ContinuousAt (actualMixedMinus n m k j l h) t ∧
      ContinuousAt (actualMixedAltPlus n m k j l h) t ∧
      ContinuousAt (actualMixedAltMinus n m k j l h) t:=by
    obtain ⟨R,A,Rd,Ad⟩:=actual_pair_jet_continuity N M J L T
    have W:ContinuousAt angularWeight t:=by
      unfold angularWeight
      have V:ContinuousAt ang t:=by unfold ang;fun_prop
      have X:ContinuousAt (fun x:ℝ=>x^2) t:=continuousAt_id.pow 2
      exact continuousAt_const.div (X.mul V) (mul_ne_zero (pow_ne_zero 2 T.1.ne') (ang_pos T).ne')
    have W0:ContinuousAt w t:=W
    have U:=(response_deriv k H T).continuousAt
    have P:ContinuousAt (fun x=>radialWeight x*responseSlope k h x) t:=(actual_leading_current_d K H T).continuousAt
    have Q:=((W0.const_mul (k^2)).mul U).add H.continuous.continuousAt
    have RA:=(((Q.neg.mul (R.sub A)).add (P.neg.mul (Rd.sub Ad))).div_const 8)
    have RB:=(((Q.neg.mul (R.add A)).add (P.neg.mul (Rd.add Ad))).div_const 8)
    have S:=(((W.const_mul k).mul U).mul (R.sub A)).div_const 8
    have V:=(((W.const_mul k).mul U).mul (R.add A)).div_const 8
    refine ⟨(RA.add (S.const_mul (n+m+k))).congr_of_eventuallyEq ?_,
      (RA.sub (S.const_mul (n+m-k))).congr_of_eventuallyEq ?_,
      (RB.add (V.const_mul (n-m+k))).congr_of_eventuallyEq ?_,
      (RB.sub (V.const_mul (n-m-k))).congr_of_eventuallyEq ?_⟩
    · filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      unfold actualMixedMax mixedMaxSource;rw [(actual_mixed_radial_derivatives N M K J L H X).1]
      unfold mixedMaxAngular mixedPairSum actualPairR actualPairA;simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.div_apply,←(weights_agree x).2];ring
    · filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      unfold actualMixedMinus mixedMinusSource;rw [(actual_mixed_radial_derivatives N M K J L H X).1]
      unfold mixedMaxAngular mixedPairSum actualPairR actualPairA;simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.div_apply,←(weights_agree x).2];ring
    · filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      unfold actualMixedAltPlus mixedDifferencePlusSource;rw [(actual_mixed_radial_derivatives N M K J L H X).2]
      unfold mixedAltAngular mixedPairDifference actualPairR actualPairA;simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.div_apply,←(weights_agree x).2];ring
    · filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      unfold actualMixedAltMinus mixedDifferenceMinusSource;rw [(actual_mixed_radial_derivatives N M K J L H X).2]
      unfold mixedAltAngular mixedPairDifference actualPairR actualPairA;simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.div_apply,←(weights_agree x).2];ring
  exact ⟨fun t T=>(C t T).1.continuousWithinAt,fun t T=>(C t T).2.1.continuousWithinAt,
    fun t T=>(C t T).2.2.1.continuousWithinAt,fun t T=>(C t T).2.2.2.continuousWithinAt⟩

#print axioms actual_mixed_generated_continuity
end AdS4CFT3.DiskQES.Angular
