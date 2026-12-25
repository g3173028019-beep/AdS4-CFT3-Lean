import AdS4CFT3.MellinOddKKAllDepthPolarizedTreeGram
import AdS4CFT3.MellinPolarizedFiniteGramBound
/-!
# Quantified physical scalar Einstein–R⁴ mixing stability

The two genuine outer physical charge channels provide an
explicit exterior-product gap. Their exact adjacent ratio
gives a rational lower bound on the full independently
computed scalar tree Gram determinant at every m=n+1.
No numerical charge table or unproved bulk/tree equality is
used in the bound. A statement about the independent bulk
mixed entry requires that shell's physical optical equality.
-/
namespace AdS4CFT3.MellinOddKKAllDepthPolarizedGapBound
open Finset
open MellinOddKKAllDepthPolarizedAdjacent (E distinct_ratio)
open MellinOddKKAllDepthPolarizedTreeGram (determinant einstein mixed contactSquare free_pos)
open MellinOddKKFiniteTwistCutFrame (contact free)
noncomputable section

theorem difference (n:ℕ):
    E (n+1) n*contact (n+1) (n+1)-
      E (n+1) (n+1)*contact (n+1) n=
      4/(6*(n:ℚ)+15)*(E (n+1) (n+1)*contact (n+1) n):=by
  have D:=distinct_ratio n
  have P:6*(n:ℚ)+15≠0:=by positivity
  rw [show 4/(6*(n:ℚ)+15)*(E (n+1) (n+1)*contact (n+1) n)=
    (4*(E (n+1) (n+1)*contact (n+1) n))/(6*(n:ℚ)+15) by ring]
  apply (eq_div_iff P).2
  linear_combination D

theorem lower (n:ℕ):
    (8/(6*(n:ℚ)+15)^2)*
      ((E (n+1) (n+1)*contact (n+1) n)^2/
        (free (n+1) n*free (n+1) (n+1)))≤determinant (n+1):=by
  let m:=n+1
  let w (b:ℕ):ℚ:=1/free m b
  have W:∀b∈range (m+1),0≤w b:=by
    intro b H
    exact div_nonneg (by norm_num) (free_pos m b (by have:=mem_range.mp H;omega)).le
  have T:=MellinPolarizedFiniteGramBound.pair_bound (range (m+1)) w (E m) (contact m) W
    (i:=n) (j:=m) (mem_range.mpr (by unfold m;omega)) (mem_range.mpr (by omega))
  have C:MellinPolarizedFiniteGramBound.determinant (range (m+1)) w (E m) (contact m)=determinant m:=by
    unfold MellinPolarizedFiniteGramBound.determinant determinant einstein mixed contactSquare w
    congr 1
    · congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring
    · congr 1;apply sum_congr rfl;intro i _;ring
  rw [C] at T
  unfold MellinPolarizedFiniteGramBound.pair w m at T
  rw [difference n] at T
  convert T using 1
  simp only [mul_pow,div_pow,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

#print axioms lower
end
end AdS4CFT3.MellinOddKKAllDepthPolarizedGapBound
