import AdS4CFT3.MellinOddKKClosedProjectedRecurrence
import AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
/-!
# Physical descendant-subtraction assembly at arbitrary actual charge and depth

The true projected Ward recurrence takes the bare physical source
and subtracts all lower primary descendants with their original
absolute head. This theorem isolates the finite arithmetic
assembly from the computation of the physical ancestor data:
the absolute source, transfer, and head equalities remain explicit
inputs. In particular it does not assume equality of any final
target primary or candidate value.
-/
namespace AdS4CFT3.MellinOddKKUniversalPhysicalResidueAssembly
open Finset
open MellinOddKKChargeReadout (spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKRelativeWeightShiftProducts (spinProduct)
noncomputable section

def ancestor (A:ℚ) (older:ℚ→ℕ→ℚ) (wave:ℚ→ℕ→ℕ→ℚ) (J:ℚ) (i k:ℕ):ℚ:=
  spinProduct A J k*older (J+2*k) i*wave (J+2*k) i k

def residual (A:ℚ) (q:ℕ) (raw:ℚ→ℚ) (older:ℚ→ℕ→ℚ)
    (wave:ℚ→ℕ→ℕ→ℚ) (J:ℚ):ℚ:=
  raw J-∑i∈range q,∑k∈range (q-i+1),ancestor A older wave J i k

private theorem attach (s t h v w w0 a o:ℚ)
    (T:t=h*v) (H:s*h=w*o) (W:w=w0*a):s*t=w0*(a*o*v):=by
  rw [T,←mul_assoc,H,W]
  ring


theorem ancestor_exact (p q l i k:ℕ) {A:ℚ} (hA:0<A)
    (older:ℚ→ℕ→ℚ) (wave:ℚ→ℕ→ℕ→ℚ)
    (H:spectrum p i (l+k)*head₀ p i (2*(l+k))=weight A (2*(l+k))*older (2*(l+k):ℕ) i)
    (T:transfer p i (2*(l+k)) (q-i) (2*l)=head₀ p i (2*(l+k))*wave (2*(l+k):ℕ) i k):
    entry p q l i (l+k)=weight A (2*l)*ancestor A older wave (2*l:ℕ) i k:=by
  have J:2*(l+k)=2*l+2*k:=by omega
  have W:= (congrArg (weight A) J).trans (MellinOddKKRelativeWeightShiftProducts.spin hA (2*l) k)
  have E:=attach (spectrum p i (l+k)) (transfer p i (2*(l+k)) (q-i) (2*l))
    (head₀ p i (2*(l+k))) (wave (2*(l+k):ℕ) i k)
    (weight A (2*(l+k))) (weight A (2*l)) (spinProduct A (2*l:ℕ) k)
    (older (2*(l+k):ℕ) i) T H W
  unfold entry ancestor
  have C:((2*(l+k):ℕ):ℚ)=((2*l:ℕ):ℚ)+2*(k:ℚ):=by push_cast; ring
  rw [C] at E
  exact E

theorem physical (p q l:ℕ) (hp:1<(p:ℚ)) {A:ℚ} (hA:0<A)
    (raw:ℚ→ℚ) (older:ℚ→ℕ→ℚ) (wave:ℚ→ℕ→ℕ→ℚ)
    (S:exactSource p q l=weight A (2*l)*raw (2*l:ℕ))
    (H:∀i∈range q,∀k∈range (q-i+1),
      spectrum p i (l+k)*head₀ p i (2*(l+k))=weight A (2*(l+k))*older (2*(l+k):ℕ) i)
    (T:∀i∈range q,∀k∈range (q-i+1),
      transfer p i (2*(l+k)) (q-i) (2*l)=head₀ p i (2*(l+k))*wave (2*(l+k):ℕ) i k):
    spectrum p q l=weight A (2*l)*residual A q raw older wave (2*l:ℕ)/head₀ p q (2*l):=by
  have E:(∑i∈range q,∑k∈range (q-i+1),entry p q l i (l+k))=
      weight A (2*l)*(∑i∈range q,∑k∈range (q-i+1),ancestor A older wave (2*l:ℕ) i k):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i I
    rw [mul_sum]
    apply sum_congr rfl
    intro k K
    exact ancestor_exact p q l i k hA older wave (H i I k K) (T i I k K)
  rw [MellinOddKKClosedProjectedRecurrence.physical p q l hp,S,E]
  unfold residual
  ring

#print axioms ancestor_exact
#print axioms physical
end
end AdS4CFT3.MellinOddKKUniversalPhysicalResidueAssembly
