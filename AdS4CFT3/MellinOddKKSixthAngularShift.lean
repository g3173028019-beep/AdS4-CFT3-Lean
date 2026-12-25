import AdS4CFT3.MellinOddKKSixthRadialAngularForm
/-!
# Exact inheritance of the original sixth-depth lower angular observations

The radial successor shifts the elementary external exponent by one and
the incoming angular momentum by two. The shifted lower-dimensional
Mack coefficient is literally the one defined by the original recursive
marked data. For every J ≥ 2, not just the regular even physical spins,
its complete weighted polynomial angular form is identical to the
fifth-depth expression at (A+1,J−2,r).
-/
namespace AdS4CFT3.MellinOddKKSixthAngularShift
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

theorem exact_shift (A:ℚ) (J r x:ℕ) (H:2≤J) :
    MellinOddKKSixthRadialAngularForm.form A J (r+1) x =
      MellinOddKKFifthRadialAngularForm.form (A+1) (J-2) r x :=by
  unfold MellinOddKKSixthRadialAngularForm.form MellinOddKKFifthRadialAngularForm.form
  dsimp only
  rw [show 13-2*(r+1)=11-2*r by omega]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  rw [show 12-2*(r+1)-j=10-2*r-j by omega]
  simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,Nat.cast_sub H,
    Nat.cast_ofNat,Nat.cast_succ]
  have a:A+(J:ℚ)-6=(A+1)+((J:ℚ)-2)-5:=by ring
  have b:A-1/2+((r:ℚ)+1)=(A+1)-1/2+(r:ℚ):=by ring
  rw [a,b]
  rw [show 2*((A+1)+((J:ℚ)-2)-5)+(x:ℚ)+12-2*((r:ℚ)+1)-(k:ℚ)=
    2*((A+1)+((J:ℚ)-2)-5)+(x:ℚ)+10-2*(r:ℚ)-(k:ℚ) by ring]

#print axioms exact_shift
end
end AdS4CFT3.MellinOddKKSixthAngularShift
