import AdS4CFT3.MellinOddRRAllOddLowRows
import AdS4CFT3.MellinOddRROddSevenTreeNormalization
/-!
# Exact reciprocal weights of the next physical odd raw spin

The three remaining denominators c=7,6,5 in the
r=1 absolute source have integer Pochhammer ratios
(1)_J/(7)_(J+1), (2)_J/(6)_(J+1), (3)_J/(5)_(J+1).
They combine to a single rational quartic numerator.
No primary spectrum or lower-twist physical cut is used.
-/
namespace AdS4CFT3.MellinOddRRAllOddLowProjectorRatios
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRROddSevenCollinearInverse (factorial_rise)
open MellinOddKKCenteredBetaMoments (one_poch)
noncomputable section

theorem first (J:ℕ):poch 1 J/poch 7 (J+1)=
    720/(((J:ℚ)+1)*(J+2)*(J+3)*(J+4)*(J+5)*(J+6)*(J+7)):=by
  rw [one_poch,show (7:ℚ)=((6:ℕ):ℚ)+1 by norm_num,factorial_rise 6]
  rw [show 6+(J+1)=(J+6)+1 by omega,Nat.factorial_succ,
    show J+6=(J+5)+1 by omega,Nat.factorial_succ,
    show J+5=(J+4)+1 by omega,Nat.factorial_succ,
    show J+4=(J+3)+1 by omega,Nat.factorial_succ,
    show J+3=(J+2)+1 by omega,Nat.factorial_succ,
    show J+2=(J+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ J]
  norm_num [Nat.factorial]
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem second (J:ℕ):poch 2 J/poch 6 (J+1)=
    120/(((J:ℚ)+2)*(J+3)*(J+4)*(J+5)*(J+6)):=by
  rw [show (2:ℚ)=((1:ℕ):ℚ)+1 by norm_num,factorial_rise 1,
    show (6:ℚ)=((5:ℕ):ℚ)+1 by norm_num,factorial_rise 5]
  rw [show 5+(J+1)=(J+5)+1 by omega,Nat.factorial_succ (J+5),
    show J+5=(J+4)+1 by omega,Nat.factorial_succ (J+4),
    show J+4=(J+3)+1 by omega,Nat.factorial_succ (J+3),
    show J+3=(J+2)+1 by omega,Nat.factorial_succ (J+2),
    show J+2=(J+1)+1 by omega,Nat.factorial_succ (J+1),
    show 1+J=J+1 by omega]
  norm_num [Nat.factorial];push_cast
  field_simp (disch:=positivity) <;> ring

theorem third (J:ℕ):poch 3 J/poch 5 (J+1)=
    12/(((J:ℚ)+3)*(J+4)*(J+5)):=by
  rw [show (3:ℚ)=((2:ℕ):ℚ)+1 by norm_num,factorial_rise 2,
    show (5:ℚ)=((4:ℕ):ℚ)+1 by norm_num,factorial_rise 4]
  rw [show 4+(J+1)=(J+4)+1 by omega,Nat.factorial_succ,
    show J+4=(J+3)+1 by omega,Nat.factorial_succ,
    show J+3=(J+2)+1 by omega,Nat.factorial_succ,
    show 2+J=J+2 by omega]
  norm_num [Nat.factorial];push_cast
  field_simp (disch:=positivity) <;> ring

def polynomial (J:ℚ):ℚ:=8*J^4+128*J^3+979*J^2+3736*J+5202

def ratio (J:ℚ):ℚ:=48*polynomial J/((J+1)*(J+2)*(J+3)*(J+4)*(J+5)*(J+6)*(J+7))

theorem combined (J:ℕ):
    155*poch 1 J/poch 7 (J+1)+126*poch 2 J/poch 6 (J+1)+32*poch 3 J/poch 5 (J+1)=ratio J:=by
  rw [mul_div_assoc,first,mul_div_assoc,second,mul_div_assoc,third]
  unfold ratio polynomial
  field_simp (disch:=positivity) <;> ring

#print axioms combined
end
end AdS4CFT3.MellinOddRRAllOddLowProjectorRatios
