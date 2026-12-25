import AdS4CFT3.MellinOddKKNewtonDepthRecurrence
/-!
# Depth recurrence at fixed deficit from the top Newton mark

The next-to-lowest physical spin uses only the outer markers
with deficit h=0,1,2. Work directly with the deficit instead
of computing a full polynomial row. The exact support rule
makes the preceding-depth indices h−2,h−1,h; all terms outside
the original degree support vanish. In particular the
arbitrary-depth near-edge evaluator requires only these same
three evolving physical coefficients.
-/
namespace AdS4CFT3.MellinOddKKNewtonDeficitRecurrence
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKBandLimitedDescendant (coeff)
noncomputable section

def deficit (z:ℚ) (M D h:ℕ):ℚ:=
  if h≤2*D then delta (profile z M D) (2*D-h) else 0

def next (z:ℚ) (M D h:ℕ) (f:ℕ→ℚ):ℚ:=
  let j:=2*(D+1)-h
  if h≤2*(D+1) then
    (((z+D)*(z+M+D)+M*j-(j:ℚ)^2)*(if 2≤h then f (h-2) else 0)+
      (j:ℚ)*(M-2*(j:ℚ)+1)*(if 1≤h then f (h-1) else 0)-
      (j:ℚ)*(j-1)*f h)/(z+D)^2
  else 0

theorem step {z:ℚ} (hz:0<z) (M D h:ℕ):
    deficit z M (D+1) h=next z M D h (deficit z M D):=by
  unfold next
  dsimp only
  by_cases H:h≤2*(D+1)
  · rw [ite_eq_left H,deficit,ite_eq_left H]
    let j:=2*(D+1)-h
    let f:=deficit z M D
    have A:delta (profile z M D) j=(if 2≤h then f (h-2) else 0):=by
      by_cases H2:2≤h
      · rw [ite_eq_left H2];unfold f deficit
        rw [ite_eq_left (by omega),show 2*D-(h-2)=j by unfold j;omega]
      · rw [ite_eq_right H2]
        exact MellinOddKKDescendantColumnProfile.vanishes z M D j (by unfold j;omega)
    have B:(j:ℚ)*delta (profile z M D) (j-1)=
        (j:ℚ)*(if 1≤h then f (h-1) else 0):=by
      by_cases J:j=0
      · rw [J];norm_num
      · by_cases H1:1≤h
        · rw [ite_eq_left H1];unfold f deficit
          rw [ite_eq_left (by unfold j at J;omega),show 2*D-(h-1)=j-1 by unfold j;omega]
        · rw [ite_eq_right H1,MellinOddKKDescendantColumnProfile.vanishes z M D (j-1) (by unfold j;omega)]
    have C:(j:ℚ)*(j-1)*delta (profile z M D) (j-2)=(j:ℚ)*(j-1)*f h:=by
      by_cases J:2≤j
      · unfold f deficit
        rw [ite_eq_left (by unfold j at J;omega),show 2*D-h=j-2 by unfold j;omega]
      · have E:j=0∨j=1:=by omega
        rcases E with E|E <;> rw [E] <;> norm_num
    change delta (profile z M (D+1)) j=
      (((z+D)*(z+M+D)+M*j-(j:ℚ)^2)*(if 2≤h then f (h-2) else 0)+
        (j:ℚ)*(M-2*(j:ℚ)+1)*(if 1≤h then f (h-1) else 0)-
        (j:ℚ)*(j-1)*f h)/(z+D)^2
    rw [MellinOddKKNewtonDepthRecurrence.exact hz]
    unfold MellinOddKKNewtonDepthRecurrence.next
    rw [A,C]
    have E:(j:ℚ)*(M-2*(j:ℚ)+1)*delta (profile z M D) (j-1)=
      (j:ℚ)*(M-2*(j:ℚ)+1)*(if 1≤h then f (h-1) else 0):=by
      linear_combination (M-2*(j:ℚ)+1)*B
    rw [E]
  · rw [ite_eq_right H,deficit,ite_eq_right H]

/-- The boundary profile has no positive degree. Only the
previous nonnegative deficits can contribute in the recursion. -/
def tower (z:ℚ) (M:ℕ):ℕ→ℕ→ℚ
  | 0,h=>if h=0 then 1 else 0
  | D+1,h=>next z M D h (tower z M D)

theorem tower_exact {z:ℚ} (hz:0<z) (M D h:ℕ):
    tower z M D h=deficit z M D h:=by
  induction D generalizing h with
  | zero=>
    unfold tower deficit
    by_cases H:h=0
    · subst h;norm_num [delta,profile,MellinOddKKCompositionQuadrature.poch]
    · rw [ite_eq_right H,ite_eq_right (by omega)]
  | succ D ih=>
    rw [tower,step hz]
    unfold next
    simp only [ih]

theorem marked {z:ℚ} (hz:0<z) (M D h:ℕ) (H:h≤2*D):
    coeff M D (2*D-h) z=(M.choose (2*D-h):ℚ)*tower z M D h:=by
  rw [tower_exact hz]
  unfold deficit coeff
  rw [ite_eq_left H]

#print axioms marked
end
end AdS4CFT3.MellinOddKKNewtonDeficitRecurrence
