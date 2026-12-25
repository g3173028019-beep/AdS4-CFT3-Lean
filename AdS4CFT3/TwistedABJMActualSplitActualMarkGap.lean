import AdS4CFT3.TwistedABJMActualSplitUniformAngularGap
import AdS4CFT3.TwistedABJMActualSplitPhysicalUnconstrainedSaddle
/-! # Quadratic error of actual paired angular marks

At fixed *actual* radial positions take the midpoint between any
test mark and the maximizer. Every pair gains its strict angular
chord surplus; the CS term is exactly affine and cancels. Full
original angle maximization bounds this surplus by the actual test
energy deficit. This uses no small-distance structure.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set
variable {N k:ℕ}{A B d:ℝ}

def actualSplitMarkedPairSquare(A B:ℝ)(x δ ε:ActualPairedRealPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,Real.exp (-|actualPairedRadialDiff x i j|)*
    (actualPairedAngleAvg δ i j-actualPairedAngleAvg ε i j)^2

theorem actual_split_marked_pair_square_nonneg(A B:ℝ)(x δ ε:ActualPairedRealPoint N):
    0≤actualSplitMarkedPairSquare A B x δ ε:=
  Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem actual_split_true_mark_gap(hN:0<N)(hk:0<k)(P:actualSplitNaturalParameters A B)
    (I:A<Real.pi/2)(J:B<Real.pi/2)(D:-d∈actualSplitAllowedAngles A B)
    (S:ActualSplitControlledSaddle N k A B d)
    (ε:ActualPairedRealPoint N)(E:ε∈actualSplitPairedAllowed N A B):
    let x:=actualSplitPhysicalRadialPoint hN S
    actualSplitUniformSlopeFloor A B/4*actualSplitMarkedPairSquare A B x S.δ ε≤
      actualSplitPhysicalRenorm k A B d x S.δ-actualSplitPhysicalRenorm k A B d x ε:=by
  dsimp only
  let x:=actualSplitPhysicalRadialPoint hN S
  let δ:=S.δ
  let m(i:Fin N):=(δ i+ε i)/2
  have OK:δ∈actualSplitPairedAllowed N A B:=actual_split_saddle_allowed S
  have MK:m∈actualSplitPairedAllowed N A B:=by
    intro i
    change -B<(δ i+ε i)/2 ∧ (δ i+ε i)/2<A
    exact ⟨by linarith [(OK i).1,(E i).1],by linarith [(OK i).2,(E i).2]⟩
  have Avg(i j:Fin N):actualPairedAngleAvg m i j=
      (actualPairedAngleAvg δ i j+actualPairedAngleAvg ε i j)/2:=by
    unfold actualPairedAngleAvg m
    ring
  have Row(i j:Fin N):
      (actualSplitPhysicalKernel A B (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)+
        actualSplitPhysicalKernel A B (actualPairedAngleAvg ε i j) (actualPairedRadialDiff x i j))/2+
        actualSplitUniformSlopeFloor A B/8*
          (Real.exp (-|actualPairedRadialDiff x i j|)*
            (actualPairedAngleAvg δ i j-actualPairedAngleAvg ε i j)^2)≤
      actualSplitPhysicalKernel A B (actualPairedAngleAvg m i j) (actualPairedRadialDiff x i j):=by
    rw [Avg]
    have U:=actual_split_uniform_kernel_midpoint_gap P I J (actualPairedRadialDiff x i j)
      (actualPairedAngleAvg δ i j) (actualPairedAngleAvg ε i j)
      (actual_split_paired_angle_allowed_avg A B δ OK i j)
      (actual_split_paired_angle_allowed_avg A B ε E i j)
    nlinarith only [U]
  have Rows:=Finset.sum_le_sum (s:=univ) fun i _=>
    Finset.sum_le_sum (s:=univ) fun j _=>Row i j
  simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum] at Rows
  change (actualSplitPhysicalPairEnergy A B x δ+actualSplitPhysicalPairEnergy A B x ε)/2+
    actualSplitUniformSlopeFloor A B/8*actualSplitMarkedPairSquare A B x δ ε≤
    actualSplitPhysicalPairEnergy A B x m at Rows
  have L:(∑i:Fin N,(d+m i)*x i)=
      ((∑i:Fin N,(d+δ i)*x i)+(∑i:Fin N,(d+ε i)*x i))/2:=by
    rw [←Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold m
    ring
  have Max:actualSplitPhysicalRenorm k A B d x m≤actualSplitPhysicalRenorm k A B d x δ:=
    (actual_split_physical_original_global_saddle hN hk P D S).2 m MK
  rw [actual_split_physical_renorm_exact k P x m MK,
    actual_split_physical_renorm_exact k P x δ OK,L] at Max
  change actualSplitUniformSlopeFloor A B/4*actualSplitMarkedPairSquare A B x δ ε≤
    actualSplitPhysicalRenorm k A B d x δ-actualSplitPhysicalRenorm k A B d x ε
  rw [actual_split_physical_renorm_exact k P x δ OK,
    actual_split_physical_renorm_exact k P x ε E]
  nlinarith only [Rows,Max]

#print axioms actual_split_true_mark_gap
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
