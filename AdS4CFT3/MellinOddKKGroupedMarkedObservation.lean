import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Group the true marked observation before exact moment evaluation

For each physical mark, the finite inner beta polynomial depends
only on the genuine angular moment. Its coefficient is independent
of the inner index k. Factoring it before evaluating the inner
sum preserves the original marked data and avoids expanding the
same high-degree Newton polynomial separately at every beta term.
-/
namespace AdS4CFT3.MellinOddKKGroupedMarkedObservation
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def inner (A J:ℚ) (d r x j:ℕ):ℚ:=
  let a:=A+J-d
  ∑k∈range (j+1),(j.choose k:ℚ)*(-1:ℚ)^k*B (A-1/2+r) (A-1/2+r) k 0*
    (x.descFactorial (2*d-2*r-j):ℚ)*poch (a+x) (j-k)*
    poch (2*a+x+2*d-2*r-k) k

theorem fifth (A:ℚ) (J r x:ℕ):
    MellinOddKKFifthRadialAngularForm.form A J r x=
      ∑j∈range (11-2*r),MellinOddKKFifthRadialAngularForm.closedCoeff A J r j*inner A J 5 r x j:=by
  unfold MellinOddKKFifthRadialAngularForm.form inner
  dsimp only
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  norm_num only [Nat.cast_ofNat]
  ring

theorem fourth (A:ℚ) (J r x:ℕ):
    MellinOddKKFourthRadialAngularForm.form A J r x=
      ∑j∈range (9-2*r),MellinOddKKFourthRadialAngularForm.closedCoeff A J r j*inner A J 4 r x j:=by
  unfold MellinOddKKFourthRadialAngularForm.form inner
  dsimp only
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  norm_num only [Nat.cast_ofNat]
  ring

#print axioms fourth
#print axioms fifth
end
end AdS4CFT3.MellinOddKKGroupedMarkedObservation
