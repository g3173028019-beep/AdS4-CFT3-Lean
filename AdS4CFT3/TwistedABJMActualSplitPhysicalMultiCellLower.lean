import AdS4CFT3.TwistedABJMActualSplitPhysicalUnconstrainedSaddle
import AdS4CFT3.TwistedABJMActualSplitPhysicalCellLiminf
/-! # Actual finite multi-cell lower comparison for the original active split saddle

Use arbitrary pairwise disjoint groups of actual physical radial
roots, assign a strict physical constant angular trial on each
group, and leave all other marks arbitrary strict angles. The
genuine full angular maximum after the real shift bounds this
test energy. The exact nonnegative long-range step residual
and all omitted true cross interactions may be dropped. Each
retained group has the exact positive-mass cell lower estimate.
The physical CS moment is kept exactly (including exterior
labels), so subsequent global continuum comparisons cannot
silently discard that term or assume the actual angular marks.
-/
noncomputable section
open scoped Classical Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset MeasureTheory
variable {N k:ℕ} {A B d:ℝ}

theorem actual_split_physical_disjoint_cell_energy_lower{C:Type*}
    (P:actualSplitNaturalParameters A B)(x ε:ActualPairedRealPoint N)
    (OK:ε∈actualSplitPairedAllowed N A B)(J:Finset C)(F:C→Finset (Fin N))
    (D:(J:Set C).PairwiseDisjoint F)(α:C→ℝ)
    (E:∀c∈J,∀i∈F c,ε i=α c):
    (∑c∈J,∑i∈F c,∑j∈F c,actualSplitPhysicalKernel A B (α c) (x i-x j))≤
      actualSplitPhysicalPairEnergy A B x ε:=by
  let G(i j:Fin N):ℝ:=actualSplitPhysicalKernel A B (actualPairedAngleAvg ε i j) (actualPairedRadialDiff x i j)
  have NN(i j:Fin N):0≤G i j:=(actual_split_physical_kernel_bounds P (actual_split_paired_angle_allowed_avg A B ε OK i j) _).1
  have K(c:C)(hc:c∈J)(i j:Fin N)(hi:i∈F c)(hj:j∈F c):
      actualSplitPhysicalKernel A B (α c) (x i-x j)=G i j:=by
    unfold G actualPairedAngleAvg actualPairedRadialDiff actualSplitPhysicalKernel
    rw [E c hc i hi,E c hc j hj,show (α c+α c)/2=α c by ring,abs_sub_comm]
  change _≤∑i:Fin N,∑j:Fin N,G i j
  calc
    _=∑c∈J,∑i∈F c,∑j∈F c,G i j:=by
      exact sum_congr rfl fun c hc=>sum_congr rfl fun i hi=>sum_congr rfl fun j hj=>K c hc i j hi hj
    _≤∑c∈J,∑i∈F c,∑j:Fin N,G i j:=
      sum_le_sum fun c _=>sum_le_sum fun i _=>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _=>NN i j
    _=∑i∈J.biUnion F,∑j:Fin N,G i j:=by rw [Finset.sum_biUnion];exact D
    _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _=>sum_nonneg fun j _=>NN i j

theorem actual_split_physical_multi_cell_scaled_lower{C:Type*}
    (hN:0<N)(hk:0<k)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d)
    (ε:ActualPairedRealPoint N)(OK:ε∈actualSplitPairedAllowed N A B)
    (J:Finset C)(F:C→Finset (Fin N))(Dis:(J:Set C).PairwiseDisjoint F)
    (α l u:C→ℝ)(AA:∀c∈J,α c∈actualSplitAllowedAngles A B)
    (LU:∀c∈J,l c<u c)
    (E:∀c∈J,∀i∈F c,ε i=α c)
    (X:∀c∈J,∀i∈F c,actualSplitPhysicalRadialPoint hN S i∈Set.Icc
      (Real.sqrt (N:ℝ)*l c) (Real.sqrt (N:ℝ)*u c))
    {H:ℝ}(H0:0≤H):
    let x:=actualSplitPhysicalRadialPoint hN S
    (∑c∈J,((F c).card:ℝ)^2*
      (∫h in (0:ℝ)..H,h^2/(Real.sqrt (N:ℝ)*(u c-l c)+h)*actualSplitPhysicalSlopeWeight A B (α c) h))-
      (k:ℝ)/(2*Real.pi)*(∑i:Fin N,(d+ε i)*x i)≤
        actualSplitPhysicalRenorm k A B d x S.δ:=by
  let x:=actualSplitPhysicalRadialPoint hN S
  have s0:0<Real.sqrt (N:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have T:(∑c∈J,((F c).card:ℝ)^2*
      (∫h in (0:ℝ)..H,h^2/(Real.sqrt (N:ℝ)*(u c-l c)+h)*actualSplitPhysicalSlopeWeight A B (α c) h))≤
      ∑c∈J,∑i∈F c,∑j∈F c,actualSplitPhysicalKernel A B (α c) (x i-x j):=by
    apply Finset.sum_le_sum
    intro c hc
    have G:=actual_split_physical_cell_lower (F c) x P (AA c hc)
      (mul_lt_mul_of_pos_left (LU c hc) s0) H0 (X c hc)
    have R:Real.sqrt (N:ℝ)*u c-Real.sqrt (N:ℝ)*l c=Real.sqrt (N:ℝ)*(u c-l c):=by ring
    rwa [R] at G
  have K:=T.trans (actual_split_physical_disjoint_cell_energy_lower P x ε OK J F Dis α E)
  have B0:=actual_equal_step_defect_nonneg x
  have R:= (actual_split_physical_original_global_saddle hN hk P D S).2 ε OK
  change _≤actualSplitPhysicalRenorm k A B d x S.δ
  rw [actual_split_physical_renorm_exact k P x ε OK] at R
  linarith

#print axioms actual_split_physical_multi_cell_scaled_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
