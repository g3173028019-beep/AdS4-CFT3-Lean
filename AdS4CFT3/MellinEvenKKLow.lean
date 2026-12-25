import AdS4CFT3.MellinEvenKKReduced
/-! # Closed low-spin forms at all external even charges -/
namespace AdS4CFT3.MellinEvenKKLow
open Finset MellinEvenKKReduced
noncomputable section
def A (t:ℚ):=t^3*(t+1)^2/(8*(2*t+1)^2*(2*t+3))
def C (t:ℚ):=t^3*(t+1)^3*(t+2)^2*(t+3)^2/(64*(2*t+1)*(2*t+3)^2*(2*t+5)^2*(2*t+7))
def B (t:ℚ):= -A t*(3*t^2+8*t+2)/(2*(2*t+5))
macro "rationalMoment" : tactic => `(tactic|
  (norm_num [R,summand,rise,Finset.sum_range_succ,MellinEvenKKOrthogonal.F,Nat.factorial,A,C]
   field_simp (disch:=positivity)
   ring))
set_option maxHeartbeats 3600000 in
theorem two₂ (x:ℚ)(h:0≤x):R x 2 2=A (x+1):=by rationalMoment
set_option maxHeartbeats 3600000 in
theorem two₃ (x:ℚ)(h:0≤x):R x 2 3=3*(x+1+2)/2*A (x+1):=by rationalMoment
set_option maxHeartbeats 3600000 in
theorem two₄ (x:ℚ)(h:0≤x):R x 2 4=(3*(x+1+2)*(x+1+3)^2/(2*(x+1)+5))*A (x+1):=by rationalMoment
set_option maxHeartbeats 8000000 in
theorem four₄ (x:ℚ)(h:0≤x):R x 4 4=C (x+1):=by rationalMoment
theorem positive (b:ℕ):0<A ((b:ℚ)+1) ∧ 0<C ((b:ℚ)+1):=by unfold A C;constructor <;>positivity
#print axioms two₄
#print axioms four₄
end
end AdS4CFT3.MellinEvenKKLow
