import AdS4CFT3.MellinOddRRAllOddUniversalTreeNormLadders
import AdS4CFT3.MellinOddKKAbsoluteLeadingFormula
/-!
# Physical leading tree coefficient at every odd charge

The actual absolute leading Ward result gives the ratio to charge
3 using only two finite charge-length shifts. This simultaneously
covers the outermost charge channel of every odd optical shell,
without a separate expansion for each finite charge. The tree
result is independent of the bulk RR numerator.
-/
namespace AdS4CFT3.MellinOddRRAllOddUniversalTreeLeading
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKAbsoluteLeadingFormula (closed)
open MellinOddRRAllOddUniversalTreeNormLadders (ladder term)
noncomputable section

def leadRatio (b J:ℕ):ℚ:=ladder (3/2) b J/ladder 2 b J

theorem leading_closed (b J:ℕ):
    closed (2*(b:ℚ)+3) J=closed 3 J*leadRatio b J:=by
  unfold closed leadRatio
  rw [show (2*(b:ℚ)+3)/2=(3/2:ℚ)+b by ring,
    show (2*(b:ℚ)+3+1)/2=2+(b:ℚ) by ring,
    term (by norm_num:0<(3/2:ℚ)) b J,
    term (by norm_num:0<(2:ℚ)) b J]
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem leading_actual (b l:ℕ):
    spectrum (2*b+3:ℕ) 0 l=spectrum 3 0 l*leadRatio b (2*l):=by
  have B:1<((2*b+3:ℕ):ℚ):=by push_cast; linarith [Nat.cast_nonneg (α:=ℚ) b]
  have E:=MellinOddKKAbsoluteLeadingFormula.actual 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at E
  rw [MellinOddKKAbsoluteLeadingFormula.actual (2*b+3) l B,E]
  push_cast
  exact leading_closed b (2*l)

#print axioms leading_actual
end
end AdS4CFT3.MellinOddRRAllOddUniversalTreeLeading
