import AdS4CFT3.TwistedABJMActualSplitActualMarkGap
import AdS4CFT3.TwistedABJMActualSplitActualGridSaturation
import AdS4CFT3.TwistedABJMActualSplitInteriorKernelLower
/-! # Original profile freezing compared to actual strict-angle grid

The untrimmed Euler voltage can lie on the physical wall. It is
used only as a reference mark; the true variational test remains
strict. Uniform Lipschitz continuity of the true profile bounds
the drift between them by the cell width and the trim fraction,
including every exterior particle. The actual pair shell budget
makes the resulting normalized error quantitatively small.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Filter Finset
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

def actualSplitPhysicalReferenceMark{N:ℕ}(θ:Fin 4→ℝ)(k:ℝ)(x:Fin N→ℝ)(i:Fin N):ℝ:=
  actualSplitUncenteredVoltage (actualSplitOrderedCharges θ) k (x i/Real.sqrt (N:ℝ))-
    actualSplitAngleCenter θ

theorem actual_split_grid_trial_allowed{N M:ℕ}(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k ε:ℝ}(K:0<k)(E:ε∈Set.Ioo 0 1)
    (x:Fin N→ℝ)(s:Fin M→ℝ):
    actualSplitGridTrial θ k ε x s∈actualSplitPairedAllowed N
      (actualSplitLowerAngle θ) (actualSplitUpperAngle θ):=by
  intro i
  unfold actualSplitGridTrial
  split <;> exact actual_split_trimmed_natural_voltage_allowed θ P Bal K E _

theorem actual_split_grid_profile_mark_pointwise{N M:ℕ}(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k ε L:ℝ}(K:0<k)(E:ε∈Set.Ioo 0 1)
    (hm:0<M)(L0:0≤L)
    (Lip:∀s t:ℝ,|actualSplitUncenteredVoltage (actualSplitOrderedCharges θ) k t-
      actualSplitUncenteredVoltage (actualSplitOrderedCharges θ) k s|≤L*|t-s|)
    (x:Fin N→ℝ)(s:Fin M→ℝ)(Sample:∀c,s c∈actualSplitRawGridCell (actualSplitOrderedCharges θ) k c)
    (i:Fin N):
    |actualSplitGridTrial θ k ε x s i-actualSplitPhysicalReferenceMark θ k x i|≤
      L*actualSplitRawGridStep (actualSplitOrderedCharges θ) k M+
        ε*max (actualSplitOrderedCharges θ).a (actualSplitOrderedCharges θ).c:=by
  let D:=actualSplitOrderedCharges θ
  let w:=actualSplitRawGridStep D k M
  let b:=max D.a D.c
  let v:=actualSplitUncenteredVoltage D k
  let t:=x i/Real.sqrt (N:ℝ)
  have ⟨H,O,BalD⟩:=actual_split_ordered_charges θ P Bal
  have w0:0<w:=actual_split_raw_grid_step_pos H O K hm
  have Abs(u:ℝ):|v u|≤b:=by
    have A: v u∈Set.Icc (-D.c) D.a:=(actual_split_uncentered_profile_angle H K u).2
    exact abs_le.mpr ⟨by linarith [A.1,le_max_right D.a D.c],A.2.trans (le_max_left _ _)⟩
  have Z(u:ℝ)(Near:|u-t|≤w):|(1-ε)*v u-v t|≤L*w+ε*b:=by
    have E1:(1-ε)*v u-v t=(v u-v t)+(-ε*v u):=by ring
    rw [E1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_neg,abs_of_nonneg E.1.le]
    have A:|v u-v t|≤L*w:=(Lip t u).trans (mul_le_mul_of_nonneg_left Near L0)
    exact add_le_add A (mul_le_mul_of_nonneg_left (Abs u) E.1.le)
  unfold actualSplitGridTrial
  split
  · rename_i classOk
    let c:=Classical.choose classOk
    have R: t∈Set.Ico (actualSplitRawGridBase D k c) (actualSplitRawGridBase D k c+w):=
      (Finset.mem_filter.mp (Classical.choose_spec classOk)).2
    have S0:s c∈Set.Ico (actualSplitRawGridBase D k c) (actualSplitRawGridBase D k c+w):=Sample c
    have V:|s c-t|≤w:=abs_le.mpr ⟨by linarith [R.2,S0.1],by linarith [R.1,S0.2]⟩
    change |(1-ε)*v (s c)-actualSplitAngleCenter θ-(v t-actualSplitAngleCenter θ)|≤L*w+ε*b
    rw [show (1-ε)*v (s c)-actualSplitAngleCenter θ-(v t-actualSplitAngleCenter θ)=(1-ε)*v (s c)-v t by ring]
    exact Z _ V
  · change |(1-ε)*v t-actualSplitAngleCenter θ-(v t-actualSplitAngleCenter θ)|≤L*w+ε*b
    rw [show (1-ε)*v t-actualSplitAngleCenter θ-(v t-actualSplitAngleCenter θ)=(1-ε)*v t-v t by ring]
    exact Z _ (by simpa using w0.le)

theorem actual_split_marked_pair_triangle(A B:ℝ){N:ℕ}(x f g h:ActualPairedRealPoint N):
    actualSplitMarkedPairSquare A B x f h≤
      2*actualSplitMarkedPairSquare A B x f g+2*actualSplitMarkedPairSquare A B x g h:=by
  unfold actualSplitMarkedPairSquare
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have U:0≤Real.exp (-|actualPairedRadialDiff x i j|):=(Real.exp_pos _).le
  have F:(actualPairedAngleAvg f i j-actualPairedAngleAvg h i j)^2≤
      2*(actualPairedAngleAvg f i j-actualPairedAngleAvg g i j)^2+
        2*(actualPairedAngleAvg g i j-actualPairedAngleAvg h i j)^2:=by
    nlinarith only [sq_nonneg
      (actualPairedAngleAvg f i j-2*actualPairedAngleAvg g i j+actualPairedAngleAvg h i j)]
  nlinarith only [mul_le_mul_of_nonneg_left F U]

theorem actual_split_marked_pair_uniform_error(A B:ℝ){N:ℕ}(x f g:ActualPairedRealPoint N)
    {e:ℝ}(e0:0≤e)(H:∀i,|f i-g i|≤e):
    actualSplitMarkedPairSquare A B x f g≤
      e^2*(∑i:Fin N,∑j:Fin N,Real.exp (-|actualPairedRadialDiff x i j|)):=by
  unfold actualSplitMarkedPairSquare
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have U:|actualPairedAngleAvg f i j-actualPairedAngleAvg g i j|≤e:=by
    unfold actualPairedAngleAvg
    rw [show (f i+f j)/2-(g i+g j)/2=((f i-g i)+(f j-g j))/2 by ring,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
    have A:=abs_add_le (f i-g i) (f j-g j)
    linarith only [A,H i,H j]
  have Z:(actualPairedAngleAvg f i j-actualPairedAngleAvg g i j)^2≤e^2:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp U).2)
      (show 0≤e+(actualPairedAngleAvg f i j-actualPairedAngleAvg g i j) by
        linarith [(abs_le.mp U).1])]
  nlinarith only [mul_le_mul_of_nonneg_left Z (Real.exp_pos (-|actualPairedRadialDiff x i j|)).le]

#print axioms actual_split_grid_profile_mark_pointwise
#print axioms actual_split_marked_pair_uniform_error
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
