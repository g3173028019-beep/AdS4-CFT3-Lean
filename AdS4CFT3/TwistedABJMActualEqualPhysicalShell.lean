import AdS4CFT3.TwistedABJMActualEqualPhysicalConcentration
/-! # Actual uniform radial shell population without assumed spacing

A unit shell has two sides, each a true diameter-one cluster.
The genuine central angular comparison controls the squared
count of each cluster. In particular every shell holds
O(N^(3/4)) labels; the maximum fraction of all labels in any
fixed-width microscopic shell tends to zero at every level
k. No separation of the actual roots was assumed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N k:ℕ}

theorem actual_equal_physical_shell_bound(hN:0<N)(S:ActualEqualPairedControlledSaddle N k)
    (c:ℝ)(n:ℕ):
    ((radialUnitShell S.x c n).card:ℝ)≤2*Real.sqrt
      (actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ)/actualEqualCentralPhaseDefect 2):=by
  let J:=radialUnitShell S.x c n
  let A:=J.filter (fun i=>c≤S.x i)
  let B:=J.filter (fun i=>¬c≤S.x i)
  have Aclose:∀i∈A,∀j∈A,|S.x j-S.x i|≤1:=by
    intro i hi j hj
    have e: c≤S.x i:=(mem_filter.mp hi).2
    have f: c≤S.x j:=(mem_filter.mp hj).2
    obtain ⟨L,U⟩:=radial_unit_shell_distance S.x c n i (mem_filter.mp hi).1
    obtain ⟨L',U'⟩:=radial_unit_shell_distance S.x c n j (mem_filter.mp hj).1
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at L U
    rw [abs_of_nonneg (sub_nonneg.mpr f)] at L' U'
    exact (abs_lt.mpr ⟨by linarith,by linarith⟩).le
  have Bclose:∀i∈B,∀j∈B,|S.x j-S.x i|≤1:=by
    intro i hi j hj
    have e:S.x i<c:=lt_of_not_ge (mem_filter.mp hi).2
    have f:S.x j<c:=lt_of_not_ge (mem_filter.mp hj).2
    obtain ⟨L,U⟩:=radial_unit_shell_distance S.x c n i (mem_filter.mp hi).1
    obtain ⟨L',U'⟩:=radial_unit_shell_distance S.x c n j (mem_filter.mp hj).1
    rw [abs_of_neg (sub_neg.mpr e)] at L U
    rw [abs_of_neg (sub_neg.mpr f)] at L' U'
    exact (abs_lt.mpr ⟨by linarith,by linarith⟩).le
  have H:=actual_equal_physical_cluster_card hN S A Aclose
  have K:=actual_equal_physical_cluster_card hN S B Bclose
  have E:A.card+B.card=J.card:=Finset.card_filter_add_card_filter_not (s:=J) (p:=fun i=>c≤S.x i)
  have F:(A.card:ℝ)+(B.card:ℝ)=(J.card:ℝ):=by exact_mod_cast E
  change (J.card:ℝ)≤_
  linarith

theorem actual_equal_physical_row_exponential_bound(hN:0<N)
    (S:ActualEqualPairedControlledSaddle N k)(c:ℝ):
    (∑j:Fin N,Real.exp (-|S.x j-c|))≤2*Real.sqrt
      (actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ)/actualEqualCentralPhaseDefect 2)/
      (1-Real.exp (-1)):=by
  exact radial_shell_exponential_weight_bound _ _ (by positivity)
    (actual_equal_physical_shell_bound hN S c)

#print axioms actual_equal_physical_shell_bound
#print axioms actual_equal_physical_row_exponential_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
