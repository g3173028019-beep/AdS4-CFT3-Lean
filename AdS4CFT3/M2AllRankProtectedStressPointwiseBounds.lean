import AdS4CFT3.M2AllRankExtremalTraceMeasurements
/-!
# Actual finite-color protected quadratic/fourth moment bounds

The original localized two-site stress insertions measure the
quadratic Wick norm Q and grouped fourth moment 2 Q² plus the
true sum of squared thermal contacts. Every diagonal Cartan
color has exactly unit contact. This yields finite-rank bounds
without any planar limit, Gaussian ensemble replacement, or
assumption about the value of a protected OPE coefficient.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Finset
open M2AllRankOrdered Oscillatory
open M2FIRankTwo (sech sech_pos sech_at_most_one)
noncomputable section
variable {N:ℕ}

theorem thermal_diag (x:Vec N) (i:Fin N):
    thermalSquare x (i,i)=1:=by
  simp [thermalSquare,pairGap,sech]

theorem thermal_nonnegative (x:Vec N) (p:Block N):
    0≤thermalSquare x p:=by unfold thermalSquare;positivity

theorem thermal_unit_bound (x:Vec N) (p:Block N):
    thermalSquare x p≤1:=by
  unfold thermalSquare
  exact pow_le_one₀ (sech_pos _).le (sech_at_most_one _)

theorem diagonal_power_dominates (x:Vec N) (j:ℕ):
    (N:ℝ)≤∑p:Block N,(thermalSquare x p)^j:=by
  rw [Fintype.sum_prod_type]
  calc
    (N:ℝ)=∑i:Fin N,(1:ℝ):=by simp
    _≤∑i:Fin N,∑k:Fin N,(thermalSquare x (i,k))^j:=by
      apply sum_le_sum
      intro i hi
      have H:(thermalSquare x (i,i))^j≤∑k:Fin N,(thermalSquare x (i,k))^j:=
        single_le_sum (fun k _=>pow_nonneg (thermal_nonnegative x (i,k)) j) (mem_univ i)
      simpa only [thermal_diag,one_pow] using H

theorem diagonal_power_upper (x:Vec N) (j:ℕ):
    (∑p:Block N,(thermalSquare x p)^j)≤(N:ℝ)^2:=by
  calc
    _≤∑_p:Block N,(1:ℝ):=by
      apply sum_le_sum
      intro p hp
      exact pow_le_one₀ (thermal_nonnegative x p) (thermal_unit_bound x p)
    _=(N:ℝ)^2:=by simp [pow_two]

theorem quadratic_bounds (x:Vec N):
    (N:ℝ)/2≤quadraticWick x∧quadraticWick x≤(N:ℝ)^2/2:=by
  have L:=diagonal_power_dominates x 1
  have U:=diagonal_power_upper x 1
  simp only [pow_one] at L U
  rw [quadratic_integrand]
  change (N:ℝ)/2≤(∑p:Block N,thermalSquare x p)/2 ∧
    (∑p:Block N,thermalSquare x p)/2≤(N:ℝ)^2/2
  constructor <;>linarith

theorem fourth_contact_lower (x:Vec N):
    2*quadraticWick x^2+N≤extremalMoment x 2:=by
  rw [second_grouped_exact]
  linarith [diagonal_power_dominates x 2]

theorem fourth_contact_upper (x:Vec N):
    extremalMoment x 2≤2*quadraticWick x^2+2*quadraticWick x:=by
  rw [second_grouped_exact,quadratic_integrand]
  have T:(∑p:Block N,(thermalSquare x p)^2)≤∑p:Block N,thermalSquare x p:=by
    apply sum_le_sum
    intro p _
    nlinarith [thermal_nonnegative x p,thermal_unit_bound x p,
      mul_nonneg (thermal_nonnegative x p) (sub_nonneg.mpr (thermal_unit_bound x p))]
  change 2*((∑p:Block N,thermalSquare x p)/2)^2+
    ∑p:Block N,(thermalSquare x p)^2≤
    2*((∑p:Block N,thermalSquare x p)/2)^2+
    2*((∑p:Block N,thermalSquare x p)/2)
  linarith

theorem rank_one_moments (x:Vec 1):
    quadraticWick x=1/2 ∧ extremalMoment x 2=3/2:=by
  have G:=quadratic_bounds x
  have H:=fourth_contact_lower x
  have U:=fourth_contact_upper x
  norm_num at G H
  have Q:quadraticWick x=1/2:=le_antisymm G.2 G.1
  refine ⟨Q,?_⟩
  rw [Q] at H U
  exact le_antisymm (by linarith) (by linarith)

end
end AdS4CFT3.M2AllRankProtectedStressBounds
