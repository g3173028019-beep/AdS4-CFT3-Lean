import AdS4CFT3.TwistedABJMActualSplitActualMarkLimit
import AdS4CFT3.QuantumCoercivity
/-! # True same-node difference-angle and one-body weighted limits

The actual chiral interaction controls paired mean angles. The
Weyl interaction, however, depends on their *difference*. The
positive definite exponential radial Green kernel converts the
mean-square estimate to the difference-square estimate without
any separation, local smoothness or positivity of the signed
individual errors. The finite identity also controls the
one-body angular deviation with its true microscopic row weight.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
open AdS4CFT3.Twisted

def actualSplitMarkedDifferenceSquare {N:ℕ}(x f g:ActualPairedRealPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,Real.exp (-|actualPairedRadialDiff x i j|)*
    (((f j-f i)/2)-((g j-g i)/2))^2

def actualSplitMarkedRowSquare {N:ℕ}(x f g:ActualPairedRealPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,Real.exp (-|actualPairedRadialDiff x i j|)*(f i-g i)^2

theorem actual_split_marked_difference_le_average{N:ℕ}(x f g:ActualPairedRealPoint N)(a b:ℝ):
    actualSplitMarkedDifferenceSquare x f g≤actualSplitMarkedPairSquare a b x f g:=by
  have G:=AdS4CFT3.QuantumGas.gram_nonneg (c:=1) (by norm_num:0<(1:ℝ)) x (fun i=>f i-g i)
  simp only [neg_mul,one_mul] at G
  have Eq:actualSplitMarkedPairSquare a b x f g-actualSplitMarkedDifferenceSquare x f g=
      ∑i:Fin N,∑j:Fin N,(f i-g i)*(f j-g j)*Real.exp (-|x i-x j|):=by
    unfold actualSplitMarkedPairSquare actualSplitMarkedDifferenceSquare actualPairedAngleAvg actualPairedRadialDiff
    simp only [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_sub_comm (x j) (x i)]
    ring
  linarith only [Eq,G]

theorem actual_split_marked_difference_nonneg{N:ℕ}(x f g:ActualPairedRealPoint N):
    0≤actualSplitMarkedDifferenceSquare x f g:=
  Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem actual_split_marked_row_nonneg{N:ℕ}(x f g:ActualPairedRealPoint N):
    0≤actualSplitMarkedRowSquare x f g:=
  Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem actual_split_marked_row_le_average{N:ℕ}(x f g:ActualPairedRealPoint N)(a b:ℝ):
    actualSplitMarkedRowSquare x f g≤2*actualSplitMarkedPairSquare a b x f g:=by
  have Eq:actualSplitMarkedPairSquare a b x f g+actualSplitMarkedDifferenceSquare x f g=
      actualSplitMarkedRowSquare x f g:=by
    unfold actualSplitMarkedPairSquare actualSplitMarkedDifferenceSquare actualSplitMarkedRowSquare
      actualPairedAngleAvg actualPairedRadialDiff
    simp only [←Finset.sum_add_distrib]
    have Point(i j:Fin N):
        Real.exp (-|x j-x i|)*((f i+f j)/2-(g i+g j)/2)^2+
        Real.exp (-|x j-x i|)*((f j-f i)/2-(g j-g i)/2)^2=
        (Real.exp (-|x j-x i|)*(f i-g i)^2+Real.exp (-|x j-x i|)*(f j-g j)^2)/2:=by ring
    simp_rw [Point]
    simp only [←Finset.sum_div,Finset.sum_add_distrib]
    have R:(∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|)*(f j-g j)^2)=
        ∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|)*(f i-g i)^2:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_sub_comm (x i) (x j)]
    rw [R]
    ring
  linarith only [Eq,actual_split_marked_difference_le_average x f g a b]

def actualSplitPhysicalDifferenceProfileError{N k:ℕ}(θ:Fin 4→ℝ)(hN:0<N)
    (S:ActualSplitControlledSaddle N k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ)):ℝ:=
  let x:=actualSplitPhysicalRadialPoint hN S
  actualSplitMarkedDifferenceSquare x S.δ (actualSplitPhysicalReferenceMark θ k x)/
    ((N:ℝ)*Real.sqrt (N:ℝ))

def actualSplitPhysicalRowProfileError{N k:ℕ}(θ:Fin 4→ℝ)(hN:0<N)
    (S:ActualSplitControlledSaddle N k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ)):ℝ:=
  let x:=actualSplitPhysicalRadialPoint hN S
  actualSplitMarkedRowSquare x S.δ (actualSplitPhysicalReferenceMark θ k x)/
    ((N:ℝ)*Real.sqrt (N:ℝ))

theorem actual_split_actual_difference_and_row_profile_limit(θ:Fin 4→ℝ)
    (P:∀i,0<θ i∧θ i<Real.pi)(Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (A:actualSplitLowerAngle θ<Real.pi/2)(B:actualSplitUpperAngle θ<Real.pi/2)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ)):
    Tendsto (fun n=>actualSplitPhysicalDifferenceProfileError θ (Nat.succ_pos n) (S n)) atTop (𝓝 0)∧
      Tendsto (fun n=>actualSplitPhysicalRowProfileError θ (Nat.succ_pos n) (S n)) atTop (𝓝 0):=by
  have L:=actual_split_actual_marked_profile_limit θ P Bal hk A B S
  have U:Tendsto (fun n=>2*actualSplitPhysicalMarkedProfileError θ (Nat.succ_pos n) (S n)) atTop (𝓝 0):=by
    simpa only [mul_zero] using L.const_mul 2
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
    · intro n
      exact div_nonneg (actual_split_marked_difference_nonneg _ _ _) (by positivity)
    · intro n
      exact div_le_div_of_nonneg_right (actual_split_marked_difference_le_average _ _ _ _ _) (by positivity)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds U
    · intro n
      exact div_nonneg (actual_split_marked_row_nonneg _ _ _) (by positivity)
    · intro n
      have J:=div_le_div_of_nonneg_right
        (actual_split_marked_row_le_average (actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n))
          (S n).δ (actualSplitPhysicalReferenceMark θ k (actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)))
          (actualSplitLowerAngle θ) (actualSplitUpperAngle θ))
        (show 0≤((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ) by positivity)
      rw [mul_div_assoc] at J
      exact J

#print axioms actual_split_marked_difference_le_average
#print axioms actual_split_actual_difference_and_row_profile_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
