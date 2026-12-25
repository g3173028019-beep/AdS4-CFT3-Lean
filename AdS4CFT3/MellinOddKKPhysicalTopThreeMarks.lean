import AdS4CFT3.MellinOddKKNewtonTopThreeRatios
import AdS4CFT3.MellinOddKKBandLimitedDescendant
/-!
# Exact upper three marked coefficients of the actual angular shell

The original finite difference is multiplied by its true
binomial occupancy multiplicity. For M≥2D, the adjacent
binomial ratio cancels the external-spin factor of the first
Newton ratio, leaving exactly −D times the highest mark.
The second ratio keeps its two physical spin denominators.
-/
namespace AdS4CFT3.MellinOddKKPhysicalTopThreeMarks
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKNewtonDeficitRecurrence (deficit)
open MellinOddKKNewtonTopThreeRatios (numerator)
noncomputable section

theorem adjacent (M D:ℕ) (H:2*D≤M) (D0:0<D):
    ((M:ℚ)-2*(D:ℚ)+1)*(M.choose (2*D-1):ℚ)=(2*(D:ℚ))*(M.choose (2*D):ℚ):=by
  have E:=Nat.choose_succ_right_eq M (2*D-1)
  rw [show 2*D-1+1=2*D by omega,show M-(2*D-1)=M-2*D+1 by omega] at E
  have F:((M.choose (2*D):ℚ)*((2*D:ℕ):ℚ))=
      (M.choose (2*D-1):ℚ)*((M-2*D+1:ℕ):ℚ):=by exact_mod_cast E
  rw [Nat.cast_add,Nat.cast_sub H] at F
  push_cast at F
  linear_combination -F

theorem preceding (M D:ℕ) (H:2*D≤M) (D0:0<D):
    ((M:ℚ)-2*(D:ℚ)+2)*(M.choose (2*D-2):ℚ)=
      (2*(D:ℚ)-1)*(M.choose (2*D-1):ℚ):=by
  have E:=Nat.choose_succ_right_eq M (2*D-2)
  rw [show 2*D-2+1=2*D-1 by omega,show M-(2*D-2)=M-2*D+2 by omega] at E
  have F:((M.choose (2*D-1):ℚ)*((2*D-1:ℕ):ℚ))=
      (M.choose (2*D-2):ℚ)*((M-2*D+2:ℕ):ℚ):=by exact_mod_cast E
  rw [Nat.cast_sub (by omega:1≤2*D),Nat.cast_add,Nat.cast_sub H] at F
  push_cast at F
  linear_combination -F

theorem mark_one {z:ℚ} (hz:0<z) (M D:ℕ) (H:2*D≤M) (D0:0<D):
    coeff M D (2*D-1) z=-(D:ℚ)*coeff M D (2*D) z:=by
  have R: deficit z M D 1=((2*(D:ℚ)-1-M)/2)*deficit z M D 0:=by
    obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:D≠0)
    exact MellinOddKKNewtonTopThreeRatios.ratio_one hz M d
  unfold deficit at R
  rw [ite_eq_left (by omega:1≤2*D),ite_eq_left (Nat.zero_le _),Nat.sub_zero] at R
  unfold coeff
  rw [R]
  have T:=adjacent M D H D0
  linear_combination -(MellinOddKKDescendantColumnMarker.delta
    (MellinOddKKDescendantColumnProfile.profile z M D) (2*D))/2*T

theorem mark_two {z:ℚ} (hz:0<z) (M D:ℕ) (H:2*D≤M) (D0:0<D):
    coeff M D (2*D-2) z=
      numerator z M D/(((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2))*coeff M D (2*D) z:=by
  have X:(2*(D:ℚ))*(2*(D:ℚ)-1)≠0:=by
    have F:(1:ℚ)≤D:=by exact_mod_cast D0
    exact mul_ne_zero (by positivity) (by linarith)
  have M0:2*(D:ℚ)≤M:=by exact_mod_cast H
  have Y:((M:ℚ)-2*D+1)≠0:=by linarith
  have Z:((M:ℚ)-2*D+2)≠0:=by linarith
  have R:=MellinOddKKNewtonTopThreeRatios.ratio_two_div hz M D D0
  unfold deficit at R
  rw [ite_eq_left (by omega:2≤2*D),ite_eq_left (Nat.zero_le _),Nat.sub_zero] at R
  have B:=adjacent M D H D0
  have C:=preceding M D H D0
  have chooseRatio:(M.choose (2*D-2):ℚ)=
      (2*(D:ℚ))*(2*(D:ℚ)-1)/(((M:ℚ)-2*D+1)*((M:ℚ)-2*D+2))*
      (M.choose (2*D):ℚ):=by
    field_simp [Y,Z]
    linear_combination ((M:ℚ)-2*D+1)*C+(2*(D:ℚ)-1)*B
  unfold coeff
  rw [R,chooseRatio]
  have T:(2*(D:ℚ)-1)≠0:=by
    have F:(1:ℚ)≤D:=by exact_mod_cast D0
    linarith
  field_simp [X,Y,Z,T] <;> ring

#print axioms mark_one
#print axioms mark_two
end
end AdS4CFT3.MellinOddKKPhysicalTopThreeMarks
