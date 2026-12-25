import AdS4CFT3.M2AllRankGroupedThermalCycles
import Mathlib.Analysis.SpecificLimits.Normed
/-! # Fixed-multiplicity generalized-free limit of grouped stress operators
A thermal cycle of length j≥2 has S_j ≤ S_1, rather than the naive
S_1^j. On a scale of order N^(3/2), therefore, every such connected
cycle disappears if the first microscopic thermal trace concentrates.
The complete normalized, finite-rank formal determinant then gives
m! times the mth power of the two-point norm: not an assumption of
independent pairings or of a linearized graviton partition function. -/
noncomputable section
open scoped Classical Topology PowerSeries
namespace AdS4CFT3.M2AllRankOrdered
open Finset PowerSeries Oscillatory Filter

def scaledCycle {n:ℕ}(a:ℝ)(x:Vec n)(j:ℕ):ℝ:=thermalCycle x (j+1)/a^(j+1)
def scaledGrade {n:ℕ}(a:ℝ)(x:Vec n)(j:ℕ):ℝ:=coeff j (extremalSeries x)/a^j

theorem scaled_thermal_recursion {n:ℕ}(a:ℝ)(x:Vec n)(m:ℕ):
    2*((m:ℝ)+1)*scaledGrade a x (m+1)=
      ∑j∈range (m+1),scaledCycle a x j*scaledGrade a x (m-j):=by
  unfold scaledGrade scaledCycle
  rw [←mul_div_assoc,literal_thermal_cycle_recursion,sum_div]
  apply sum_congr rfl
  intro j hj
  have eq:(j+1)+(m-j)=m+1:=by have:=mem_range.mp hj;omega
  rw [div_mul_div_comm,←pow_add,eq]

variable {I:Type*} {L:Filter I} {r:I→ℕ} (x:(i:I)→Vec (r i)) (a:I→ℝ) {g:ℝ}

theorem scaled_cyclic_clusters (large:Tendsto a L atTop)
    (first:Tendsto (fun i=>scaledCycle (a i) (x i) 0) L (𝓝 g))(j:ℕ):
    Tendsto (fun i=>scaledCycle (a i) (x i) j) L (𝓝 (if j=0 then g else 0)):=by
  cases j with
  | zero=>simpa using first
  | succ j=>
    simp only [Nat.succ_ne_zero,if_false]
    have pos:∀ᶠ i in L,0<a i:=large.eventually (eventually_gt_atTop 0)
    have van:=first.div_atTop ((tendsto_pow_atTop (by omega:j+1≠0)).comp large)
    apply squeeze_zero' _ _ van
    · filter_upwards [pos] with i hi;exact div_nonneg (power_trace_le_first (x i) (j+1)).1 (pow_nonneg hi.le _)
    · filter_upwards [pos] with i hi
      change thermalCycle (x i) ((j+1)+1)/(a i)^((j+1)+1)≤thermalCycle (x i) (0+1)/(a i)^(0+1)/(a i)^(j+1)
      rw [Nat.zero_add,pow_one,div_div,←pow_succ',show (j+1)+1=(j+1).succ from rfl]
      exact div_le_div_of_nonneg_right (power_trace_le_first (x i) (j+1)).2 (pow_nonneg hi.le _)

theorem all_scaled_extremal_coefficients (large:Tendsto a L atTop)
    (first:Tendsto (fun i=>scaledCycle (a i) (x i) 0) L (𝓝 g))(m:ℕ):
    Tendsto (fun i=>scaledGrade (a i) (x i) m) L (𝓝 ((g/2)^m/(m.factorial:ℝ))):=by
  induction m using Nat.strong_induction_on with
  | ind m ih=>
    cases m with
    | zero=>
      simpa only [scaledGrade,coeff_zero_eq_constantCoeff_apply,vacuum_normalized_series,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=L))
    | succ n=>
      let A(j:ℕ):ℝ:=(if j=0 then g else 0)*((g/2)^(n-j)/((n-j).factorial:ℝ))
      have e(j:ℕ)(hj:j∈range (n+1)):Tendsto
          (fun i=>scaledCycle (a i) (x i) j*scaledGrade (a i) (x i) (n-j)) L (𝓝 (A j)):=
        (scaled_cyclic_clusters x a large first j).mul (ih (n-j) (by omega))
      have h:= (tendsto_finsetSum (range (n+1)) e).div_const (2*((n:ℝ)+1))
      have row:(∑j∈range (n+1),A j)=g*((g/2)^n/(n.factorial:ℝ)):=by
        simp [A,ite_mul]
      rw [row] at h
      have val:g*((g/2)^n/(n.factorial:ℝ))/(2*((n:ℝ)+1))=
          (g/2)^(n+1)/((n+1).factorial:ℝ):=by
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ];ring
      rw [val] at h
      apply h.congr;intro i
      rw [←scaled_thermal_recursion]
      exact mul_div_cancel_left₀ _ (by positivity)

theorem full_fixed_m_gaussian_stress (large:Tendsto a L atTop)
    (first:Tendsto (fun i=>scaledCycle (a i) (x i) 0) L (𝓝 g))(m:ℕ):
    Tendsto (fun i=>extremalMoment (x i) m/(a i)^m) L (𝓝 ((m.factorial:ℝ)*(g/2)^m)):=by
  have h:=(all_scaled_extremal_coefficients x a large first m).const_mul ((m.factorial:ℝ)^2)
  have nz:(m.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero m
  rw [show (m.factorial:ℝ)^2*((g/2)^m/(m.factorial:ℝ))=(m.factorial:ℝ)*(g/2)^m by field_simp] at h
  exact h.congr (fun i=>by dsimp [scaledGrade,extremalMoment];ring)

#print axioms scaled_cyclic_clusters
#print axioms full_fixed_m_gaussian_stress
end AdS4CFT3.M2AllRankOrdered
