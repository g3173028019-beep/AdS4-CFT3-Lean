import AdS4CFT3.TwistedABJMActualEqualCentralKernelCoercivity
import AdS4CFT3.TwistedABJMActualEqualPhysicalConcentration
/-! # True aggregate O(N^(3/2)) microscopic interaction weight

The exact original central phase arctangent gives a global
positive exponential floor for the physical kernel. Combined
with the actual central angular comparison, this controls
the aggregate exponential interactions, and all aggregate
exterior radial shells, without postulating the spacing or
shape of any true physical solution.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N k:ℕ}

theorem actual_equal_physical_aggregate_exponential(hN:0<N)
    (S:ActualEqualPairedControlledSaddle N k):
    (∑i:Fin N,∑j:Fin N,Real.exp (-|S.x j-S.x i|))≤
      Real.pi*actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have K:(∑i:Fin N,∑j:Fin N,Real.exp (-|S.x j-S.x i|)/Real.pi)≤
      actualEqualCentralPairEnergy S.x:=by
    unfold actualEqualCentralPairEnergy
    exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>actual_equal_central_kernel_global_lower _
  have H:=K.trans (actual_equal_physical_central_pair_cap hN S)
  simp_rw [←Finset.sum_div] at H
  rw [div_le_iff₀ Real.pi_pos] at H
  convert H using 1 <;> ring

theorem actual_equal_physical_aggregate_far_exponential(hN:0<N)
    (S:ActualEqualPairedControlledSaddle N k){T:ℝ}(T0:0≤T):
    (∑i:Fin N,∑j:Fin N,if T≤|S.x j-S.x i|
        then Real.exp (-2*|S.x j-S.x i|) else 0)≤
      Real.exp (-T)*(Real.pi*actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ)):=by
  calc
    _≤∑i:Fin N,∑j:Fin N,Real.exp (-T)*Real.exp (-|S.x j-S.x i|):=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      split
      · rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      · positivity
    _=Real.exp (-T)*(∑i:Fin N,∑j:Fin N,Real.exp (-|S.x j-S.x i|)):=by
      simp only [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (actual_equal_physical_aggregate_exponential hN S) (by positivity)

#print axioms actual_equal_physical_aggregate_exponential
#print axioms actual_equal_physical_aggregate_far_exponential
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
