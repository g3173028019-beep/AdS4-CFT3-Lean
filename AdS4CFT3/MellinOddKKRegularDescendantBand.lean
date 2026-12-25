import AdS4CFT3.MellinOddKKContinuousDescendantAngular
import AdS4CFT3.MellinOddKKPhysicalWardSpinBand
/-!
# All regular rational charges obey the physical descendant triangle

The external charge is never replaced by an integer during this
proof. Every allowed coefficient is an explicit finite sum in the
same continuous variable, and every forbidden angular input vanishes
before a trial primary is substituted into the source equation.
-/
namespace AdS4CFT3.MellinOddKKRegularDescendantBand
open Finset
open MellinOddKKChargeReadout (a₀ head₀ mag₀ mesh₀ block₀)
open MellinOddKKMixedLegBarnesMoment (measure ordinary)
open MellinOddKKContinuousDescendantAngular (physical_mesh radialWeight)
open MellinOddKKPhysicalWardSpinBand (projected markers basis)
noncomputable section

def column (A:ℚ) (J d n:ℕ):ℚ:=
  ∑r∈range (min d (J/2)+1),radialWeight A J d r*
    projected (J-2*r) (d-r) n (A+r) (A-1/2+r) (A+d)

theorem actual_mesh {A:ℚ} (H:1/2<A) (J d n:ℕ):mesh₀ A J d n=column A J d n:=by
  unfold mesh₀;rw [←ordinary,physical_mesh H J d];simp only [map_sum,map_smul,smul_eq_mul]
  unfold column;apply sum_congr rfl;intro r hr
  rw [MellinOddKKBandLimitedDescendant.integrate (show 0<A+d by linarith [Nat.cast_nonneg (α:=ℚ) d])
    (basis J) _ _ _ _ _ (by omega),markers]

theorem actual {p:ℚ} (hp:1<p) (i J d n:ℕ):
    block₀ p i J d n=head₀ p i J*mag₀ (a₀ p+i) J d*column (a₀ p+i) J d n:=by
  unfold block₀;dsimp only;rw [actual_mesh (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i])]

theorem absent {p:ℚ} (hp:1<p) (i J d n:ℕ) (forbidden:n+2*d<J):block₀ p i J d n=0:=by
  rw [actual hp];unfold column
  rw [sum_eq_zero];simp
  intro r hr;apply mul_eq_zero_of_right;unfold projected;apply sum_eq_zero;intro j hj
  have R:=mem_range.mp hr;have K:=mem_range.mp hj
  rw [if_pos (by omega)]

#print axioms actual
#print axioms absent
end
end AdS4CFT3.MellinOddKKRegularDescendantBand
