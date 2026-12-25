import AdS4CFT3.MellinOddKKClosedCollinearProjection
/-! A general finite spin-band is recovered pointwise by the exact triangular collinear inverse. -/
namespace AdS4CFT3.MellinOddKKCollinearBandProjection
open Finset
open MellinOddKKClosedCollinearProjection (project one linear finite_sum)
open MellinOddKKPhysicalCollinearKernel (kernel)
noncomputable section

def band (s J:ℕ) (w:ℕ→ℚ) (L:ℕ):ℚ:=
  if s≤L ∧ L≤J then w (L-s) else 0

theorem project_band {A:ℚ} (hA:1/2<A) {s J:ℕ} (SJ:s≤J) (w:ℕ→ℚ) (L:ℕ):
    project A (fun n=>∑k∈range (J-s+1),w k*kernel A (s+k) n) L=band s J w L:=by
  rw [finite_sum];simp_rw [linear,one hA]
  unfold band
  by_cases H:s≤L ∧ L≤J
  · rw [ite_eq_left H]
    have mem:L-s∈range (J-s+1):=mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem (L-s) mem]
    · rw [ite_eq_left (by omega),mul_one]
    · intro b hb ne;rw [ite_eq_right (by omega),mul_zero]
  · rw [ite_eq_right H];apply sum_eq_zero;intro k hk
    have K:=mem_range.mp hk
    rw [ite_eq_right (by omega),mul_zero]

#print axioms project_band
end
end AdS4CFT3.MellinOddKKCollinearBandProjection
