import AdS4CFT3.MellinOddKKAnySourceNormalizedInverse
/-!
# Uniqueness and superposition of original physical Ward expansions

The true odd-charge physical Ward window determines every
primary uniquely, even before choosing a normalization of
the independently supplied interaction source. Any two
expansions of the same physical row have identical primary
coefficients by exact decreasing radial induction. Distinct
independent source rows can also be superposed at the actual
Ward level; the normalized physical inversion is the linear
one already derived, not a separate fitted OPE ansatz.
-/
namespace AdS4CFT3.MellinOddKKPhysicalWardSourceUniqueness
open Finset
open MellinOddKKAnyPhysicalWardSource (Expansion physical entry)
open MellinOddKKChargeReadout (block₀)
noncomputable section

theorem unique (p:ℕ) (hp:1<(p:ℚ)) (row g h:ℕ→ℕ→ℚ)
    (G:Expansion p row g) (H:Expansion p row h) (q l:ℕ):g q l=h q l:=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q IH=>
    rw [physical p hp row g G q l,physical p hp row h H q l]
    have E:(∑i∈range q,∑k∈range (q-i+1),entry p g q l i (l+k))=
        ∑i∈range q,∑k∈range (q-i+1),entry p h q l i (l+k):=by
      apply sum_congr rfl
      intro i I
      apply sum_congr rfl
      intro k _
      unfold entry
      rw [IH i (mem_range.mp I)]
    rw [E]

theorem expansion_linear (p:ℕ) (row₁ row₂ g₁ g₂:ℕ→ℕ→ℚ)
    (G:Expansion p row₁ g₁) (H:Expansion p row₂ g₂) (c d:ℚ):
    Expansion p (fun q n=>c*row₁ q n+d*row₂ q n)
      (fun q l=>c*g₁ q l+d*g₂ q l):=by
  intro q l n N
  dsimp only
  rw [G q l n N,H q l n N,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

#print axioms unique
#print axioms expansion_linear
end
end AdS4CFT3.MellinOddKKPhysicalWardSourceUniqueness
