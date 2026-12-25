import AdS4CFT3.MellinOddKKNewtonDeficitRecurrence
/-!
# Exact local update of the three physical upper Newton coefficients

These are the only marker coefficients required by the
lowest-plus-two physical descendant. Specializing the
general deficit recurrence gives a closed triangular
three-variable update, with no summation over prior markers.
All factors are the original signed Newton differences.
-/
namespace AdS4CFT3.MellinOddKKNewtonTopThreeSteps
open MellinOddKKNewtonDeficitRecurrence (deficit next)
noncomputable section

theorem top {z:ℚ} (hz:0<z) (M D:ℕ):
    (z+D)^2*deficit z M (D+1) 0=
      -(2*(D:ℚ)+2)*(2*(D:ℚ)+1)*deficit z M D 0:=by
  rw [MellinOddKKNewtonDeficitRecurrence.step hz]
  unfold next
  norm_num only [Nat.zero_le,Nat.sub_zero,ite_true,show ¬2≤(0:ℕ) by decide,
    show ¬1≤(0:ℕ) by decide,ite_false,mul_zero,zero_add,zero_sub]
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem one {z:ℚ} (hz:0<z) (M D:ℕ):
    (z+D)^2*deficit z M (D+1) 1=
      (2*(D:ℚ)+1)*((M:ℚ)-4*(D:ℚ)-1)*deficit z M D 0-
        (2*(D:ℚ)+1)*(2*(D:ℚ))*deficit z M D 1:=by
  rw [MellinOddKKNewtonDeficitRecurrence.step hz]
  unfold next
  rw [ite_eq_left (by omega),ite_eq_right (by decide:¬2≤(1:ℕ)),ite_eq_left (by decide:1≤(1:ℕ)),
    show 2*(D+1)-1=2*D+1 by omega]
  norm_num only [Nat.sub_self,mul_zero,zero_add]
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem two {z:ℚ} (hz:0<z) (M D:ℕ):
    (z+D)^2*deficit z M (D+1) 2=
      ((z+D)*(z+M+D)+2*(M:ℚ)*D-4*(D:ℚ)^2)*deficit z M D 0+
        2*(D:ℚ)*((M:ℚ)-4*(D:ℚ)+1)*deficit z M D 1-
        2*(D:ℚ)*(2*(D:ℚ)-1)*deficit z M D 2:=by
  rw [MellinOddKKNewtonDeficitRecurrence.step hz]
  unfold next
  rw [ite_eq_left (by omega),ite_eq_left (by decide:2≤(2:ℕ)),ite_eq_left (by decide:1≤(2:ℕ)),
    show 2*(D+1)-2=2*D by omega]
  norm_num only [Nat.sub_self,show (2:ℕ)-1=1 by decide]
  push_cast
  field_simp (disch:=positivity) <;> ring

#print axioms top
#print axioms one
#print axioms two
end
end AdS4CFT3.MellinOddKKNewtonTopThreeSteps
