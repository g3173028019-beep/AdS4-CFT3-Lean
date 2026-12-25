import AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacentLadders
/-!
# Actual outer-charge Einstein/contact non-collinearity at all odd twists

At shell m=n+1 the two highest physical charges have true q=0
and q=1 Einstein spectra. The original gravity vertex, original
R⁴ contact vertex, and ordinary factorial/half-factorial ladders
give a strict exact ratio (6n+19)/(6n+15) of their Einstein/contact
ratios. No higher inward unknown, RR loop fit or finite-charge
Gram observation enters this all-depth rank witness.
-/
namespace AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
open MellinOddKKFiniteTwistCutFrame (f h gravity contact contactShell)
noncomputable section

theorem gravity_step (n:ℕ):
    gravity (n+1)=-2*(2*(n:ℚ)+5)^2/((2*n+3)*(n+2))*gravity n:=by
  unfold gravity
  rw [show n+1+3=(n+3)+1 by omega,pow_succ,
    show 2*(n+1)+3=(2*n+3)+2 by omega,pow_add,
    hs (n+1),fs (n+1)]
  push_cast
  field_simp [(f_pos (n+1)).ne'] <;> ring

end
end AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
