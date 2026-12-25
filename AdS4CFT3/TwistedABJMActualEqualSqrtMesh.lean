import AdS4CFT3.TwistedABJMActualEqualAnglePairedEnergy
import AdS4CFT3.TwistedABJMActualRadialShellSpacing
import AdS4CFT3.TwistedABJMActualEqualAngleFullShortKernel
/-! # Deterministic square-root-scale trial mesh for actual Yang--Yang energy

The finite ordered trial has spacing exactly N^(-1/2), which is
used only for comparison with the true global saddle and never
asserted of the physical roots. Its range is bounded by sqrt N,
and its true rank-scaled sum of short-range interactions is
uniform in the allowed angles all the way up to the strict walls.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
variable {N:ℕ}

def actualEqualSqrtMesh(N:ℕ):ActualPairedRealPoint N:=
  fun i=>(i.val:ℝ)/Real.sqrt (N:ℝ)

theorem actual_equal_sqrt_mesh_monotone(N:ℕ):Monotone (actualEqualSqrtMesh N):=by
  intro i j H
  exact div_le_div_of_nonneg_right (by exact_mod_cast H) (Real.sqrt_nonneg _)

theorem actual_equal_sqrt_mesh_bound(hN:0<N)(i:Fin N):
    |actualEqualSqrtMesh N i|≤Real.sqrt (N:ℝ):=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have sq:=Real.sq_sqrt n0.le
  have hi:(i.val:ℝ)≤N:=by exact_mod_cast i.isLt.le
  unfold actualEqualSqrtMesh
  rw [abs_of_nonneg (by positivity),div_le_iff₀ s0]
  nlinarith

theorem actual_equal_sqrt_mesh_spacing(hN:0<N)(i j:Fin N)(h:i≠j):
    1/Real.sqrt (N:ℝ)≤|actualEqualSqrtMesh N i-actualEqualSqrtMesh N j|:=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  unfold actualEqualSqrtMesh
  rw [←sub_div,abs_div,abs_of_pos s0]
  apply div_le_div_of_nonneg_right _ s0.le
  rcases lt_or_gt_of_ne h with H|H
  · have E:(i.val:ℝ)+1≤(j.val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt H
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have E:(j.val:ℝ)+1≤(i.val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt H
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem actual_equal_sqrt_mesh_row(hN:0<N)(c:ℝ):
    (∑j:Fin N,Real.exp (-|actualEqualSqrtMesh N j-c|))≤
      4*Real.sqrt (N:ℝ)/(1-Real.exp (-1)):=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have s1:1≤Real.sqrt (N:ℝ):=by
    rw [←Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast hN
  have d0:0<1-Real.exp (-1):=by
    apply sub_pos.mpr
    rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num)
  apply radial_shell_exponential_weight_bound _ _ (by positivity)
  intro n
  have H:=radial_unit_shell_count_of_spacing (actualEqualSqrtMesh N) c n
    (show 0<1/Real.sqrt (N:ℝ) by positivity) (actual_equal_sqrt_mesh_spacing hN)
  rw [one_div_div,div_one] at H
  linarith

theorem actual_equal_sqrt_mesh_short_pair_cap(hN:0<N)
    (δ:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N):
    (∑i:Fin N,∑j:Fin N,actualEqualShortKernel
      (actualPairedRadialDiff (actualEqualSqrtMesh N) i j) (actualPairedAngleAvg δ i j))≤
      (8/(1-Real.exp (-1)))*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have H(i:Fin N):(∑j:Fin N,actualEqualShortKernel
      (actualPairedRadialDiff (actualEqualSqrtMesh N) i j) (actualPairedAngleAvg δ i j))≤
      8*Real.sqrt (N:ℝ)/(1-Real.exp (-1)):=by
    calc
      _≤∑j:Fin N,2*Real.exp (-|actualEqualSqrtMesh N j-actualEqualSqrtMesh N i|):=
        Finset.sum_le_sum (fun j _=>(actual_equal_short_kernel_full_bounds _ _
          (actual_paired_angle_allowed_avg δ A i j)).2)
      _=2*∑j:Fin N,Real.exp (-|actualEqualSqrtMesh N j-actualEqualSqrtMesh N i|):=by
        rw [Finset.mul_sum]
      _≤_:=by
        convert mul_le_mul_of_nonneg_left (actual_equal_sqrt_mesh_row hN (actualEqualSqrtMesh N i)) (by norm_num:(0:ℝ)≤2) using 1 <;> ring
  calc
    _≤∑i:Fin N,8*Real.sqrt (N:ℝ)/(1-Real.exp (-1)):=Finset.sum_le_sum (fun i _=>H i)
    _=_:=by simp [nsmul_eq_mul];ring

#print axioms actual_equal_sqrt_mesh_row
#print axioms actual_equal_sqrt_mesh_short_pair_cap
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
