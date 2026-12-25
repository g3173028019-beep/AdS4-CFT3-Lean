import AdS4CFT3.DiskQESAngularMixedExceptionalLowerWeights

/-!
# Actual mixed generated source axis exterior for three distributed modes

The actual leading compact-interior sources are three independent
Green responses. On a common neighborhood of the physical axis
their genuine heights and slopes equal the regular homogeneous
branches with three fixed amplitudes. Local eventual equality
also identifies the true total radial current derivatives.
Thus every signed cubic interaction source inherits the exact
regular-branch mixed coefficient; the axis weights are not proved
only for an abstract hypothetical mode combination.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk

def actualMixedMax (n m k : ℝ) (j l h : ℝ→ℝ) :=
  mixedMaxSource n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
    (response k h) (responseSlope k h)
def actualMixedMinus (n m k : ℝ) (j l h : ℝ→ℝ) :=
  mixedMinusSource n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
    (response k h) (responseSlope k h)
def actualMixedAltPlus (n m k : ℝ) (j l h : ℝ→ℝ) :=
  mixedDifferencePlusSource n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
    (response k h) (responseSlope k h)
def actualMixedAltMinus (n m k : ℝ) (j l h : ℝ→ℝ) :=
  mixedDifferenceMinusSource n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
    (response k h) (responseSlope k h)

theorem actual_mixed_axis_sources (n m k : ℝ) {j l h : ℝ→ℝ}
    (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h):
    ∀ᶠ t in 𝓝[<] (1:ℝ),
      actualMixedMax n m k j l h t=
        -((exteriorAmplitude n j*exteriorAmplitude m l*exteriorAmplitude k h*n*m*k)/8)*
          (mixedAxisJet n m k t+(n+m+k)*mixedAxisPoly n m t/t^2)*B (n+m+k) t ∧
      actualMixedMinus n m k j l h t=
        -((exteriorAmplitude n j*exteriorAmplitude m l*exteriorAmplitude k h*n*m*k)/8)*
          mixedSumMinusFactor n m k t*B (n+m+k) t/(axisGap t)^2 ∧
      actualMixedAltPlus n m k j l h t=
        ((exteriorAmplitude n j*exteriorAmplitude m l*exteriorAmplitude k h*n*m*k)/8)*
          mixedAltPlusFactor n m k t*B (n+m+k) t/(axisGap t)^2 ∧
      actualMixedAltMinus n m k j l h t=
        ((exteriorAmplitude n j*exteriorAmplitude m l*exteriorAmplitude k h*n*m*k)/8)*
          mixedAltMinusFactor n m k t*B (n+m+k) t/(axisGap t)^2 := by
  let c:=exteriorAmplitude n j
  let d:=exteriorAmplitude m l
  let e:=exteriorAmplitude k h
  have S:∀ᶠ t in 𝓝[<] (1:ℝ),
      (response n j t=c*U n t ∧ responseSlope n j t=c*vel n t) ∧
      (response m l t=d*U m t ∧ responseSlope m l t=d*vel m t) ∧
      (response k h t=e*U k t ∧ responseSlope k h t=e*vel k t):=by
    filter_upwards [actual_axis_exterior n J,actual_axis_exterior m L,actual_axis_exterior k H] with t A C D
    exact ⟨A,C,D⟩
  obtain ⟨a,A,F⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp S
  filter_upwards [Ioo_mem_nhdsLT (show max 0 a<1 from max_lt zero_lt_one A)] with t T
  have V:t∈Ioo (0:ℝ) 1:=⟨(le_max_left _ _).trans_lt T.1,T.2⟩
  have W:t∈Ioo a 1:=⟨(le_max_right _ _).trans_lt T.1,T.2⟩
  have D1:deriv (mixedMaxRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
       (response k h) (responseSlope k h)) t=
      deriv (mixedMaxRadial n m k (fun x=>c*U n x) (fun x=>c*vel n x)
       (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x)) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds W.1 W.2] with x X
    obtain ⟨⟨A,B⟩,⟨C,D⟩,⟨E,G⟩⟩:=F X
    unfold mixedMaxRadial mixedPairSum;rw [A,B,C,D,G]
  have D2:deriv (mixedAltRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
       (response k h) (responseSlope k h)) t=
      deriv (mixedAltRadial n m k (fun x=>c*U n x) (fun x=>c*vel n x)
       (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x)) t:=by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds W.1 W.2] with x X
    obtain ⟨⟨A,B⟩,⟨C,D⟩,⟨E,G⟩⟩:=F X
    unfold mixedAltRadial mixedPairDifference;rw [A,B,C,D,G]
  have Q1:mixedMaxAngular n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
       (response k h) (responseSlope k h) t=
      mixedMaxAngular n m k (fun x=>c*U n x) (fun x=>c*vel n x)
       (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x) t:=by
    obtain ⟨⟨A,B⟩,⟨C,D⟩,⟨E,G⟩⟩:=F W
    unfold mixedMaxAngular mixedPairSum;rw [A,B,C,D,E]
  have Q2:mixedAltAngular n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
       (response k h) (responseSlope k h) t=
      mixedAltAngular n m k (fun x=>c*U n x) (fun x=>c*vel n x)
       (fun x=>d*U m x) (fun x=>d*vel m x) (fun x=>e*U k x) (fun x=>e*vel k x) t:=by
    obtain ⟨⟨A,B⟩,⟨C,D⟩,⟨E,G⟩⟩:=F W
    unfold mixedAltAngular mixedPairDifference;rw [A,B,C,D,E]
  refine ⟨?_,?_,?_,?_⟩
  · unfold actualMixedMax mixedMaxSource
    rw [D1,Q1]
    exact mixed_max_source_exact n m k c d e V
  · unfold actualMixedMinus mixedMinusSource
    rw [D1,Q1]
    exact mixed_regular_sum_minus_source n m k c d e V
  · unfold actualMixedAltPlus mixedDifferencePlusSource
    rw [D2,Q2]
    exact (mixed_regular_difference_sources n m k c d e V).1
  · unfold actualMixedAltMinus mixedDifferenceMinusSource
    rw [D2,Q2]
    exact (mixed_regular_difference_sources n m k c d e V).2

theorem actual_mixed_max_axis_limits (n m k : ℝ) (N : 1<n+m+k) {j l h : ℝ→ℝ}
    (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h):
    (∃L:ℝ,Tendsto (fun t=>anchorMode (n+m+k) t*actualMixedMax n m k j l h t) (𝓝[<] (1:ℝ)) (𝓝 L)) ∧
    (∃L:ℝ,Tendsto (fun t=>U (n+m+k) t*actualMixedMax n m k j l h t) (𝓝[<] (1:ℝ)) (𝓝 L)) := by
  let c:=exteriorAmplitude n j
  let d:=exteriorAmplitude m l
  let e:=exteriorAmplitude k h
  let f:=fun t:ℝ=> -(c*d*e*n*m*k/8)*(mixedAxisJet n m k t+(n+m+k)*mixedAxisPoly n m t/t^2)*
      ((1+(n+m+k)*t)*(B (n+m+k) t)^2-(1-(n+m+k)*t))/wr (n+m+k)
  let g:=fun t:ℝ=> -(c*d*e*n*m*k/8)*(mixedAxisJet n m k t+(n+m+k)*mixedAxisPoly n m t/t^2)*
      (1+(n+m+k)*t)*(B (n+m+k) t)^2
  have B0:=B_axis_continuous (show 0<n+m+k by linarith only [N])
  have F:ContinuousAt f 1:=by unfold f mixedAxisJet mixedAxisPoly;fun_prop (disch:=norm_num)
  have G:ContinuousAt g 1:=by unfold g mixedAxisJet mixedAxisPoly;fun_prop (disch:=norm_num)
  constructor
  · refine ⟨f 1,?_⟩
    apply (F.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [actual_mixed_axis_sources n m k J L H,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E.1];exact (mixed_max_axis_weights n m k c d e N T).1.symm
  · refine ⟨g 1,?_⟩
    apply (G.continuousWithinAt.tendsto (s:=Iio (1:ℝ))).congr'
    filter_upwards [actual_mixed_axis_sources n m k J L H,Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t E T
    rw [E.1];exact (mixed_max_axis_weights n m k c d e N T).2.symm

#print axioms actual_mixed_axis_sources
#print axioms actual_mixed_max_axis_limits
end AdS4CFT3.DiskQES.Angular
