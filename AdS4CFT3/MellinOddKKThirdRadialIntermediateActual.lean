import AdS4CFT3.MellinOddKKThirdRadialIntermediateShellFormsR0K1
import AdS4CFT3.MellinOddKKThirdRadialIntermediateShellFormsR1K1
import AdS4CFT3.MellinOddKKThirdRadialIntermediateShellFormsR0K2
import AdS4CFT3.MellinOddKKThirdRadialIntermediateShellFormsR1K2
import AdS4CFT3.MellinOddKKThirdRadialIntermediateShellFormsR2K2
/-!
# The two intermediate third-depth actual physical waves, J≥6

Use the exact original shell support r≤k for target J−2k.
The previously checked individual rational shell identities
are added and multiplied by the original absolute Ward head.
There is no angular-spin interpolation in the derivation.
The exceptional J=2 and J=4 clipped bands are separate.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialIntermediateActual
open Finset
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKThirdRadialInverseForm (shell)
open MellinOddKKThirdRadialIntermediateShellForms
noncomputable section

theorem finite {A:ℚ} (hA:1/2<A) (u k:ℕ) (hu:3≤u) (K:1≤k∧k≤2):
    direct A (2*u) 3 (2*(u-k))=∑r∈range (k+1),shell A (2*u) r k:=by
  unfold direct
  rw [show (2*u-2*(u-k))/2=k by omega,min_eq_right (by omega:k≤3),mul_sum]
  apply sum_congr rfl;intro r hr
  have R:r≤k:=by have:=mem_range.mp hr;omega
  rw [←MellinOddKKThirdRadialInverseForm.shell_exact hA u r k hu K R]
  ring

theorem normalized_one {A:ℚ} (hA:1/2<A) (u:ℕ) (hu:3≤u):
    direct A (2*u) 3 (2*(u-1))=wave1 A (2*u:ℕ):=by
  rw [finite hA u 1 hu (by decide)]
  simp only [show (1:ℕ)+1=2 by decide,sum_range_succ,sum_range_zero,zero_add]
  have H:6≤2*u:=by omega
  rw [MellinOddKKThirdRadialIntermediateShellFormsR0K1.physical hA H,
    MellinOddKKThirdRadialIntermediateShellFormsR1K1.physical hA H]
  unfold shell01 shell11 wave1
  have A0:0<A:=by linarith
  have J0:(6:ℚ)≤(2*u:ℕ):=by exact_mod_cast H
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem normalized_two {A:ℚ} (hA:1/2<A) (u:ℕ) (hu:3≤u):
    direct A (2*u) 3 (2*(u-2))=wave2 A (2*u:ℕ):=by
  rw [finite hA u 2 hu (by decide)]
  simp only [show (2:ℕ)+1=3 by decide,sum_range_succ,sum_range_zero,zero_add]
  have H:6≤2*u:=by omega
  rw [MellinOddKKThirdRadialIntermediateShellFormsR0K2.physical hA H,
    MellinOddKKThirdRadialIntermediateShellFormsR1K2.physical hA H,
    MellinOddKKThirdRadialIntermediateShellFormsR2K2.physical hA H]
  unfold shell02 shell12 shell22 wave2
  have A0:0<A:=by linarith
  have J0:(6:ℚ)≤(2*u:ℕ):=by exact_mod_cast H
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem actual_one (p i u:ℕ) (hp:1<(p:ℚ)) (hu:3≤u):
    transfer p i (2*u) 3 (2*(u-1))=head₀ p i (2*u)*wave1 (a₀ p+i) (2*u:ℕ):=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i u 3 _ hp (by omega),
    normalized_one (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]) u hu]

theorem actual_two (p i u:ℕ) (hp:1<(p:ℚ)) (hu:3≤u):
    transfer p i (2*u) 3 (2*(u-2))=head₀ p i (2*u)*wave2 (a₀ p+i) (2*u:ℕ):=by
  rw [MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i u 3 _ hp (by omega),
    normalized_two (by unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]) u hu]

#print axioms actual_one
#print axioms actual_two
end
end AdS4CFT3.MellinOddKKThirdRadialIntermediateActual
