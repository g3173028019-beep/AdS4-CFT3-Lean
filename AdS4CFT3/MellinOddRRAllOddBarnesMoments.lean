import AdS4CFT3.MellinOddRRAllOddBarnesMomentFactors
/-!
# Exact cubic weighted all-odd Barnes column sums

Lowering the positive extra denominator turns multiplication
by k into the difference of neighboring denominator rows.
Multiplying successively by k−1 and k−2 gives the actual
falling-factorial moments, including the signed k=0 branch.
No radial or Barnes summation is truncated.
-/
namespace AdS4CFT3.MellinOddRRAllOddBarnesMoments
open Real
open MellinOddRRAllOddBarnesWeights (W lower_real)
open MellinOddRRAllOddBarnesGauss (S summed)
open MellinOddRRAllOddBarnesMomentFactors (S₁ S₂ S₃ first_base second_base first_step second_step third_step)
noncomputable section

theorem term1 (r j k:ℕ):
    (k:ℝ)*(W r (j+1) k:ℝ)=(W r j k:ℝ)-((r:ℝ)+4+j)*(W r (j+1) k:ℝ):=by
  linear_combination (lower_real r j k)

theorem term2 (r j k:ℕ):
    (k:ℝ)*(k-1)*(W r (j+1) k:ℝ)=
      (k:ℝ)*(W r j k:ℝ)-((r:ℝ)+5+j)*((k:ℝ)*(W r (j+1) k:ℝ)):=by
  linear_combination ((k:ℝ))*(lower_real r j k)

theorem term3 (r j k:ℕ):
    (k:ℝ)*(k-1)*(k-2)*(W r (j+1) k:ℝ)=
      (k:ℝ)*(k-1)*(W r j k:ℝ)-((r:ℝ)+6+j)*((k:ℝ)*(k-1)*(W r (j+1) k:ℝ)):=by
  linear_combination ((k:ℝ)*(k-1))*(lower_real r j k)

theorem summed1 (r j:ℕ):HasSum (fun k:ℕ=>(k:ℝ)*(W r j k:ℝ)) ((S₁ r j:ℝ)/π):=by
  cases j with
  | zero=>
    rw [first_base]
    push_cast
    convert MellinOddRRAllOddMoments.summed1 r using 1 <;> (try simp only [W]) <;> ring
  | succ j=>
    have H:=(summed r j).sub ((summed r (j+1)).mul_left ((r:ℝ)+4+j))
    have E:((S r j:ℝ)/π)-((r:ℝ)+4+j)*((S r (j+1):ℝ)/π)=(S₁ r (j+1):ℝ)/π:=by
      rw [first_step]
      push_cast;ring
    rw [E] at H
    exact H.congr_fun (term1 r j)

theorem summed2 (r j:ℕ):HasSum (fun k:ℕ=>(k:ℝ)*(k-1)*(W r j k:ℝ)) ((S₂ r j:ℝ)/π):=by
  cases j with
  | zero=>
    rw [second_base]
    push_cast
    convert MellinOddRRAllOddMoments.summed2 r using 1 <;> (try simp only [W]) <;> ring
  | succ j=>
    have H:=(summed1 r j).sub ((summed1 r (j+1)).mul_left ((r:ℝ)+5+j))
    have E:((S₁ r j:ℝ)/π)-((r:ℝ)+5+j)*((S₁ r (j+1):ℝ)/π)=(S₂ r (j+1):ℝ)/π:=by
      rw [second_step];push_cast;ring
    rw [E] at H
    exact H.congr_fun (term2 r j)

theorem summed3 (r j:ℕ):
    HasSum (fun k:ℕ=>(k:ℝ)*(k-1)*(k-2)*(W r (j+1) k:ℝ)) ((S₃ r (j+1):ℝ)/π):=by
  have H:=(summed2 r j).sub ((summed2 r (j+1)).mul_left ((r:ℝ)+6+j))
  have E:((S₂ r j:ℝ)/π)-((r:ℝ)+6+j)*((S₂ r (j+1):ℝ)/π)=(S₃ r (j+1):ℝ)/π:=by
    rw [third_step];push_cast;ring
  rw [E] at H
  exact H.congr_fun (term3 r j)

#print axioms summed1
#print axioms summed2
#print axioms summed3
end
end AdS4CFT3.MellinOddRRAllOddBarnesMoments
