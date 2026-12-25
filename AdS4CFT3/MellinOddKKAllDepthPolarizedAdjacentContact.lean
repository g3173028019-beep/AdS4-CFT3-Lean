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

theorem contact_step (n:ℕ):
    contact (n+1) (n+1)=-(4*(n:ℚ)+13)/((n+1)*(2*n+3))*contact (n+1) n:=by
  unfold contact
  rw [show n+1+3=(n+3)+1 by omega,pow_succ,
    show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add,fs (2*n+1+1),fs (2*n+1),
    show n+1+(n+1)+5=(n+1+n+5)+1 by omega,hs (n+1+n+5),
    Nat.sub_self,show n+1-n=1 by omega]
  norm_num [f]
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem contact_ne (m b:ℕ):contact m b≠0:=by
  have C:0<contactShell m:=by
    unfold contactShell
    exact div_pos (mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) (h_pos _)) (h_pos _)) (h_pos _)
  unfold contact
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) C.ne')
    (div_ne_zero (by positivity) (f_pos _).ne')) (div_ne_zero (h_pos _).ne' (f_pos _).ne')

end
end AdS4CFT3.MellinOddKKAllDepthPolarizedAdjacent
