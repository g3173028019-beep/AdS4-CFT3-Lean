import AdS4CFT3.D4FluxActualCartanMismatchHarmonicSum
import AdS4CFT3.D4FluxActualCartanMonogenicHaarRank

/-! # Nonrecursive all-degree true ordinary Spin Cartan rank

Solve the already verified actual Cartan-refined Fischer
recurrence without summing long alternating character
series. Write S(n,A) for the scalar binomial multiplicity
at minimum orbital degree A; it obeys S(n+1,A+1)=S(n,A).
For Cartan sign-pattern matching Weyl chirality the
monogenic count is S(n,A)+3 S(n,A+2); for opposite
chirality it is 3 S(n,A+1)+S(n,A+3). These short positive
formulas follow from the exact harmonic mismatch sums
and the two coupled Fischer recurrences, at every degree.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanOrdinaryClosedMultiplicity
open D4FluxActualCartanMismatchHarmonicSum (scalarFromMinimum harmonicFromMinimum exact_harmonic_minimum)
open D4FluxActualCartanMonogenicHaarRank (monoMultiplicity true_monogenic_rank actual_signed_cartan_lens_rank cartanHaar)
open D4FluxActualCartanFockMismatchCount (referenceChirality positivePattern baseDegree)
open D4FluxActualCartanSpinScalarComponents (allOdd)
open D4FluxActualCartanOrdinaryFischerSpaces (monoCartan)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def monoFromMinimum (n A:ℕ) (matching:Bool):ℕ:=
  if matching then scalarFromMinimum n A+3*scalarFromMinimum n (A+2)
  else 3*scalarFromMinimum n (A+1)+scalarFromMinimum n (A+3)

theorem shiftMinimum (n A:ℕ):scalarFromMinimum (n+1) (A+1)=scalarFromMinimum n A:=by
  simp [scalarFromMinimum,Nat.add_le_add_iff_right,Nat.add_sub_add_right]

theorem shifted_two (n A:ℕ):scalarFromMinimum (n+1) (A+2)=scalarFromMinimum n (A+1):=
  shiftMinimum n (A+1)
theorem shifted_three (n A:ℕ):scalarFromMinimum (n+1) (A+3)=scalarFromMinimum n (A+2):=
  shiftMinimum n (A+2)
theorem shifted_four (n A:ℕ):scalarFromMinimum (n+1) (A+4)=scalarFromMinimum n (A+3):=
  shiftMinimum n (A+3)

theorem actual_minimum_recursion (n A:ℕ) (b:Bool):
    monoFromMinimum (n+1) A b+monoFromMinimum n A (!b)=harmonicFromMinimum (n+1) A b:=by
  cases b
  · simp only [monoFromMinimum,harmonicFromMinimum,Bool.false_eq_true,if_false,Bool.not_false,if_true,
      shiftMinimum,shifted_three]
    omega
  · simp only [monoFromMinimum,harmonicFromMinimum,if_true,Bool.not_true,Bool.false_eq_true,if_false,
      shifted_two,shifted_four,Nat.add_assoc]
    rw [show A+(2+1)=A+3 by omega]
    omega

theorem above_zero (A:ℕ) (H:0<A):scalarFromMinimum 0 A=0:=by
  unfold scalarFromMinimum
  rw [if_neg (by omega)]

theorem actual_minimum_ground (A:ℕ) (b:Bool):monoFromMinimum 0 A b=harmonicFromMinimum 0 A b:=by
  have A1:scalarFromMinimum 0 (A+1)=0:=above_zero _ (by omega)
  have A2:scalarFromMinimum 0 (A+2)=0:=above_zero _ (by omega)
  have A3:scalarFromMinimum 0 (A+3)=0:=above_zero _ (by omega)
  have A4:scalarFromMinimum 0 (A+4)=0:=above_zero _ (by omega)
  cases b <;>simp [monoFromMinimum,harmonicFromMinimum,A1,A2,A3,A4]

theorem matching_flip : ∀c r:Bool,decide ((!c)=r)=(!decide (c=r)):=by decide

theorem mono_minimum_exact (q:Fin 4→ℤ) (Q:allOdd q) (n:ℕ) (c:Bool):
    monoMultiplicity q n c=monoFromMinimum n (baseDegree q) (decide (c=referenceChirality (positivePattern q))):=by
  induction n generalizing c with
  | zero=>
    change D4FluxActualCartanHarmonicSpinRank.harmonicMultiplicity c 0 q=_
    rw [exact_harmonic_minimum q Q c 0,actual_minimum_ground]
  | succ n IH=>
    change D4FluxActualCartanHarmonicSpinRank.harmonicMultiplicity c (n+1) q-monoMultiplicity q n (!c)=_
    rw [exact_harmonic_minimum q Q c (n+1),IH (!c),matching_flip]
    exact (Nat.eq_sub_of_add_eq (actual_minimum_recursion n (baseDegree q)
      (decide (c=referenceChirality (positivePattern q))))).symm

theorem true_closed_ordinary_rank (q:Fin 4→ℤ) (Q:allOdd q) (n:ℕ) (c:Bool):
    Module.finrank ℂ (monoCartan c n q)=
      monoFromMinimum n (baseDegree q) (decide (c=referenceChirality (positivePattern q))):=by
  rw [true_monogenic_rank,mono_minimum_exact q Q n c]

theorem true_closed_signed_lens_rank (q:Fin 4→ℤ) (Q:allOdd q) (n k:ℕ) (hk:0<k) (r m:ℤ) (c sgn:Bool)
    (E:∑a:Fin 4,q a=2*r):
    Module.finrank ℂ (LinearMap.range (cartanHaar c n k q m sgn))=
      if (k:ℤ)∣r-m then monoFromMinimum n (baseDegree q)
        (decide ((if sgn then !c else c)=referenceChirality (positivePattern q))) else 0:=by
  rw [actual_signed_cartan_lens_rank c n k hk q r m sgn E,mono_minimum_exact q Q]

end D4FluxActualCartanOrdinaryClosedMultiplicity
#print axioms AdS4CFT3.D4FluxActualCartanOrdinaryClosedMultiplicity.true_closed_signed_lens_rank
