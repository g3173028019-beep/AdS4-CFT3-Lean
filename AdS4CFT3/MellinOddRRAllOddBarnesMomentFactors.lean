import AdS4CFT3.MellinOddRRAllOddBarnesGauss
/-!
# All odd RR factorial moments after arbitrary extra Barnes denominator

The degree-three physical pole numerator needs moments
k, k(k−1), and k(k−1)(k−2), with the latter only after
at least one extra Barnes denominator. The exact shifts
of the current unweighted sum give the three formulas.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesMomentFactors
open MellinOddRRAllOddBarnesGauss (S D base S_step S_base)
open MellinOddRRAllOddMomentCoefficients (D₀ D₁ D₂ half_nonzero)
noncomputable section

def S₁ (r j:ℕ):ℚ:=(3/2)*((r:ℚ)-1/2)*S r j/((j:ℚ)+2)
def S₂ (r j:ℕ):ℚ:=(5/2)*((r:ℚ)+1/2)*S₁ r j/((j:ℚ)+1)
def S₃ (r j:ℕ):ℚ:=(7/2)*((r:ℚ)+3/2)*S₂ r j/(j:ℚ)

theorem first_base (r:ℕ):S₁ r 0=16/(35*D₁ r):=by
  unfold S₁
  rw [S_base]
  unfold base D₀ D₁
  norm_num only [Nat.cast_zero,zero_add]
  field_simp [half_nonzero r,show 2*(r:ℚ)+1≠0 by positivity,show 2*(r:ℚ)+3≠0 by positivity] <;> ring

theorem second_base (r:ℕ):S₂ r 0=4/(7*D₂ r):=by
  unfold S₂
  rw [first_base]
  unfold D₁ D₂
  norm_num only [Nat.cast_zero,zero_add,div_one]
  field_simp (disch:=positivity) <;> ring

theorem first_step (r j:ℕ):
    S₁ r (j+1)=S r j-((r:ℚ)+4+j)*S r (j+1):=by
  unfold S₁
  rw [S_step]
  unfold D
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem second_step (r j:ℕ):
    S₂ r (j+1)=S₁ r j-((r:ℚ)+5+j)*S₁ r (j+1):=by
  unfold S₂ S₁
  rw [S_step]
  unfold D
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem third_step (r j:ℕ):
    S₃ r (j+1)=S₂ r j-((r:ℚ)+6+j)*S₂ r (j+1):=by
  unfold S₃ S₂ S₁
  rw [S_step]
  unfold D
  push_cast
  field_simp (disch:=positivity) <;> ring

#print axioms first_step
#print axioms second_step
#print axioms third_step
end
end AdS4CFT3.MellinOddRRAllOddBarnesMomentFactors
