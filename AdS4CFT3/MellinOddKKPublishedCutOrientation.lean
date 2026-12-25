import AdS4CFT3.MellinOddKKPublishedSpinTree
import AdS4CFT3.MellinOddKKFiniteTwistTreeLoop
/-!
# Absolute sign of the literal published odd mixed product

The ACR main-text R⁴ vertex (2207.11138, eq. 2.19) uses
(-1)^((p+3)/2), already equal to the project's contact sign. The
ancillary Einstein entries have the opposite orientation to the
repository's Mellin/Ward extraction. For the first three complete
published twists, using both source signs literally gives minus the
internally calibrated loop. This is not an ambiguity of normalized
charge fractions and is not resolved by flipping both tree factors.
The explicit comparison is limited to channels actually supplied
by the ancillary, not an extrapolation to all signed CFT data.
-/
namespace AdS4CFT3.MellinOddKKPublishedCutOrientation
open Finset
open MellinOddKKPublishedSpinTree (printed)
open MellinOddKKFiniteTwistCutFrame (contact free loop charge)
open MellinOddKKFiniteTwistTreeLoop (data)
def einstein (m b:ℕ):ℚ:=(printed (m-b) b 0).getD 0
def literal (m b:ℕ):ℚ:=einstein m b*contact m b/free m b
def signed (m:ℕ) (F:ℚ→ℚ):ℚ:=∑b∈range (m+1),literal m b*F (charge m b)
theorem contact_sign (b:ℕ):(-1:ℚ)^((2*b+3+3)/2)=(-1)^(b+3):=by congr 1;omega
theorem available:∀m:Fin 3,∀b:Fin (m.val+1),(printed (m.val-b.val) b.val 0).isSome=true:=by decide +kernel
theorem local_sign:∀m:Fin 3,∀b:Fin (m.val+1),literal m b= -(loop m*data m b):=by decide +kernel
theorem all_weights {m:ℕ} (d:m≤2) (F:ℚ→ℚ):
    signed m F= -(loop m)*(∑b∈range (m+1),data m b*F (charge m b)):=by
  unfold signed;rw [mul_sum];apply sum_congr rfl;intro b dom
  have same:=local_sign (⟨m,by omega⟩:Fin 3) (⟨b,mem_range.mp dom⟩:Fin (m+1))
  change literal m b= -(loop m*data m b) at same
  rw [same];ring
theorem original_totals:∀m:Fin 3,signed m (fun _=>1)= -loop m:=by decide +kernel
theorem threshold:signed 0 (fun _=>1)= -1828915200 ∧ loop 0=1828915200:=by decide +kernel
theorem different (m:Fin 3):signed m (fun _=>1)≠loop m:=by
  rw [original_totals]
  have P:=MellinOddKKFiniteTwistCutFrame.positive_through_seven (⟨m.val,by omega⟩:Fin 8)
  change 0<loop m at P;linarith
theorem normalized {m:ℕ} (d:m≤2) (F:ℚ→ℚ):
    signed m F/signed m (fun _=>1)=∑b∈range (m+1),data m b*F (charge m b):=by
  have E:=original_totals (⟨m,by omega⟩:Fin 3)
  have P:=MellinOddKKFiniteTwistCutFrame.positive_through_seven (⟨m,by omega⟩:Fin 8)
  change signed m (fun _=>1)= -loop m at E;change 0<loop m at P
  rw [E,all_weights d F];field_simp [P.ne']
theorem required_orientation (c:ℚ):signed 0 (fun _=>1)=c*loop 0 ↔ c= -1:=by
  rw [threshold.1,threshold.2];constructor <;> intro H <;> linarith
#print axioms different
#print axioms normalized
end AdS4CFT3.MellinOddKKPublishedCutOrientation
