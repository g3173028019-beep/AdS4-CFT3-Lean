import AdS4CFT3.MellinOddKKLoopPoleCalculus
/-!
# Closed spin-zero projection of the unorbifolded mixed absorptive loop

The quartic is the one-loop Mellin input, expressed in the rising
basis adapted to the original alternating residue sum. Its four
shifts give an exact polynomial at *every* odd shell. This is an
all-shell loop theorem, not evidence for the separate tree primaries
beyond the exhaustively measured twists.
-/
namespace AdS4CFT3.MellinOddKKLoopPoleQuartic
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFiniteTwistCutFrame (poles projected quartic spinZeroForm)
open MellinOddKKLoopPoleCalculus (ordinate tower moment)
def coeff (a:ℚ):Fin 5→ℚ:=![11200*a^4-33320*a^3+46940*a^2-33010*a+9261,
  -44800*a^3+32760*a^2-38720*a+8190,67200*a^2+34440*a+25380,-44800*a-33880,11200]
theorem polynomial (v a:ℚ):quartic (2*v+7)=∑j:Fin 5,coeff a j*poch (a+v) j.val:=by
  norm_num [coeff,quartic,Fin.sum_univ_succ,poch];ring
theorem split (m:ℕ):poles m (fun i=>quartic (2*(i:ℚ)+7))=
    ∑j:Fin 5,coeff (ordinate m) j*poles m (fun i=>poch (ordinate m+i) j.val):=by
  unfold poles
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=range (m+1))]
  apply sum_congr rfl;intro i hi
  rw [polynomial (i:ℚ) (ordinate m),mul_sum]
  apply sum_congr rfl;intro j _;ring
theorem unscaled (m:ℕ):poles m (fun i=>quartic (2*(i:ℚ)+7))=tower m 0*spinZeroForm m:=by
  rw [split]
  calc
    _=tower m 0*(∑j:Fin 5,coeff (ordinate m) j*moment m j.val):=by
      rw [mul_sum];apply sum_congr rfl;intro j _
      rw [MellinOddKKLoopPoleCalculus.inverted,MellinOddKKLoopPoleCalculus.normalized m j.val];ring
    _=_:=by
      congr 1
      norm_num [coeff,ordinate,moment,Fin.sum_univ_succ,poch,spinZeroForm]
      ring
theorem entire (m:ℕ):projected m=spinZeroForm m:=by
  unfold projected;rw [unscaled,MellinOddKKLoopPoleCalculus.baseline,mul_div_cancel_left₀ _ (MellinOddKKLoopPoleCalculus.positive m 0).ne']
#print axioms entire
end AdS4CFT3.MellinOddKKLoopPoleQuartic
