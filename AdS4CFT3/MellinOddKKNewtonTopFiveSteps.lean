import AdS4CFT3.MellinOddKKNewtonTopThreeSteps
/-!
# Exact fourth and fifth upper Newton updates at every depth

The next physical wave above the already solved near-lowest
wave requires the five top marked coefficients. The original
signed profile recurrence gives the two new local updates.
Their true support requires D≥1; the smaller depths are
handled by the original deficit clipping.
-/
namespace AdS4CFT3.MellinOddKKNewtonTopFiveSteps
open MellinOddKKNewtonDeficitRecurrence (deficit next)
noncomputable section

def kernel (z M d j:ℚ):ℚ:=(z+d)*(z+M+d)+M*j-j^2

theorem three {z:ℚ} (hz:0<z) (M D:ℕ) (H:1≤D):
    (z+D)^2*deficit z M (D+1) 3=
      kernel z M D (2*(D:ℚ)-1)*deficit z M D 1+
      (2*(D:ℚ)-1)*((M:ℚ)-4*(D:ℚ)+3)*deficit z M D 2-
      (2*(D:ℚ)-1)*(2*(D:ℚ)-2)*deficit z M D 3:=by
  rw [MellinOddKKNewtonDeficitRecurrence.step hz]
  unfold next
  rw [ite_eq_left (by omega),ite_eq_left (by decide:2≤(3:ℕ)),ite_eq_left (by decide:1≤(3:ℕ)),
    show 2*(D+1)-3=2*D-1 by omega]
  norm_num only [show (3:ℕ)-2=1 by decide,show (3:ℕ)-1=2 by decide]
  rw [Nat.cast_sub (by omega:1≤2*D)]
  push_cast
  unfold kernel
  field_simp (disch:=positivity) <;> ring

theorem four {z:ℚ} (hz:0<z) (M D:ℕ) (H:1≤D):
    (z+D)^2*deficit z M (D+1) 4=
      kernel z M D (2*(D:ℚ)-2)*deficit z M D 2+
      (2*(D:ℚ)-2)*((M:ℚ)-4*(D:ℚ)+5)*deficit z M D 3-
      (2*(D:ℚ)-2)*(2*(D:ℚ)-3)*deficit z M D 4:=by
  rw [MellinOddKKNewtonDeficitRecurrence.step hz]
  unfold next
  rw [ite_eq_left (by omega),ite_eq_left (by decide:2≤(4:ℕ)),ite_eq_left (by decide:1≤(4:ℕ)),
    show 2*(D+1)-4=2*D-2 by omega]
  norm_num only [show (4:ℕ)-2=2 by decide,show (4:ℕ)-1=3 by decide]
  rw [Nat.cast_sub (by omega:2≤2*D)]
  push_cast
  unfold kernel
  field_simp (disch:=positivity) <;> ring

#print axioms three
#print axioms four
end
end AdS4CFT3.MellinOddKKNewtonTopFiveSteps
