import AdS4CFT3.MellinOddKKNewtonIndexDifference
import AdS4CFT3.MellinOddKKBandLimitedDescendant
/-!
# Exact local radial-depth recurrence of every original angular marker

The physical degree-2D column profile has one new quadratic
factor per increase of D. Its Newton finite differences
therefore satisfy a local three-term relation in the original
marker index. The recursion is valid at all regular external
charges and total spins, including boundary indices zero and
one; no extrapolation from small radial tables is involved.
-/
namespace AdS4CFT3.MellinOddKKNewtonDepthRecurrence
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKNewtonIndexDifference (linear index square)
noncomputable section

theorem profile_succ {z:ℚ} (hz:0<z) (M D k:ℕ):
    (z+D)^2*profile z M (D+1) k=
      ((z+D)*(z+M+D)+M*k-(k:ℚ)^2)*profile z M D k:=by
  unfold profile
  simp only [poch]
  have P:poch z D≠0:=(positive hz _).ne'
  have Z:z+(D:ℚ)≠0:=by positivity
  field_simp [P,Z] <;> ring

theorem denominator {z:ℚ} (hz:0<z) (M D j:ℕ):
    (z+D)^2*delta (profile z M (D+1)) j=
      ((z+D)*(z+M+D)+M*j-(j:ℚ)^2)*delta (profile z M D) j+
        (j:ℚ)*(M-2*(j:ℚ)+1)*delta (profile z M D) (j-1)-
        (j:ℚ)*(j-1)*delta (profile z M D) (j-2):=by
  have E:(z+D)^2*delta (profile z M (D+1)) j=
      delta (fun k:ℕ=>((z+D)*(z+M+D)+(M:ℚ)*(k:ℚ)-(k:ℚ)^2)*profile z M D k) j:=by
    unfold delta;rw [mul_sum]
    apply sum_congr rfl;intro k hk
    rw [show (z+D)^2*((-1:ℚ)^(j-k)*(j.choose k:ℚ)*profile z M (D+1) k)=
      (-1:ℚ)^(j-k)*(j.choose k:ℚ)*((z+D)^2*profile z M (D+1) k) by ring,
      profile_succ hz]
  rw [E]
  have F:(fun k:ℕ=>((z+D)*(z+M+D)+(M:ℚ)*(k:ℚ)-(k:ℚ)^2)*profile z M D k)=
      fun k:ℕ=>((z+D)*(z+M+D)+(M:ℚ)*(k:ℚ)+(-1:ℚ)*(k:ℚ)^2)*profile z M D k:=by funext k;ring
  rw [F,linear,index,square]
  ring

def next (z:ℚ) (M D j:ℕ) (f:ℕ→ℚ):ℚ:=
  (((z+D)*(z+M+D)+M*j-(j:ℚ)^2)*f j+
    (j:ℚ)*(M-2*(j:ℚ)+1)*f (j-1)-(j:ℚ)*(j-1)*f (j-2))/(z+D)^2

theorem exact {z:ℚ} (hz:0<z) (M D j:ℕ):
    delta (profile z M (D+1)) j=next z M D j (delta (profile z M D)):=by
  unfold next
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm];exact denominator hz M D j

def ladder (z:ℚ) (M:ℕ):ℕ→ℕ→ℚ
  | 0,j=>if j=0 then 1 else 0
  | D+1,j=>next z M D j (ladder z M D)

theorem ladder_exact {z:ℚ} (hz:0<z) (M D j:ℕ):
    ladder z M D j=delta (profile z M D) j:=by
  induction D generalizing j with
  | zero=>
    unfold ladder
    by_cases J:j=0
    · subst j;norm_num [delta,profile,poch]
    · rw [if_neg J,MellinOddKKDescendantColumnProfile.vanishes z M 0 j (by omega)]
  | succ D ih=>
    rw [ladder,exact hz]
    unfold next
    simp only [ih]

theorem physical_mark {z:ℚ} (hz:0<z) (M D j:ℕ):
    coeff M D j z=(M.choose j:ℚ)*ladder z M D j:=by
  rw [ladder_exact hz];rfl

#print axioms physical_mark
end
end AdS4CFT3.MellinOddKKNewtonDepthRecurrence
