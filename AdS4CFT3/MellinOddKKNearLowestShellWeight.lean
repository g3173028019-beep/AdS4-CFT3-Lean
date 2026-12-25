import AdS4CFT3.MellinOddKKNearLowestShellRatioClosed
import AdS4CFT3.MellinOddKKNearLowestWeightedRadialSum
/-!
# Separate the shared physical near-lowest factor from each radial shell

Under original radial shifts z=A+r, M=J−2r, D=d−r
the shell ratio has only the two simple r-dependent factors
in the established weighted radial contraction. Every other
factor is a common physical charge/spin/depth expression.
The separation is exact for all retained original shells.
-/
namespace AdS4CFT3.MellinOddKKNearLowestShellWeight
open MellinOddKKNearLowestShellRatioClosed (ratio)
open MellinOddKKNearLowestWeightedRadialSum (weight)
noncomputable section

def common (A:ℚ) (J d:ℕ):ℚ:=
  let a:ℚ:=A+J-d;let s:ℚ:=(J:ℚ)-2*d;
  -(J+2*A)*a*(A+d-1)*(J+2*A-1)*(a+1)/
    ((s+1)*(s+2)*(2*J+4*A-1)*(2*a+1))

set_option maxRecDepth 4000 in
theorem exact {A:ℚ} (hA:1/2<A) (J d r:ℕ) (H:2*d≤J) (R:r<d):
    ratio (A+r) (J-2*r:ℕ) (d-r:ℕ)=common A J d*weight A J d r:=by
  have r0:(r:ℚ)+1≤d:=by exact_mod_cast R
  have J0:2*(d:ℚ)≤J:=by exact_mod_cast H
  unfold ratio common weight
  dsimp only
  rw [Nat.cast_sub (by omega:2*r≤J),Nat.cast_sub (by omega:r≤d)]
  push_cast
  field_simp (disch:=first | positivity | linarith) <;> ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKNearLowestShellWeight
