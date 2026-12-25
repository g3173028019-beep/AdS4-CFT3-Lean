import AdS4CFT3.MellinOddRRAllOddFifthShellOptical
import AdS4CFT3.MellinOddKKUniversalPhysicalResidueAssembly
/-!
# Depth-independent absolute RR optical residue assembly

The exact physical recurrence, shifted first-shell source and
absolute Ward transfer are kept as original quantities. At
arbitrary inward shell r, explicit input equalities give the
true raw RR source ratio, each preceding physical absolute
primary head, and each physical normalized descendant transfer.
The theorem removes precisely the triangular finite Ward window.
If the independently established tree prediction and absolute
head ratio agree with that residual, the original physical
optical equality follows. Neither the earlier nor final
primary coefficient is assumed from a numerical observation.
-/
namespace AdS4CFT3.MellinOddRRAllOddUniversalOpticalAssembly
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve absHead absTransfer head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddFifthShellData (shapeProduct)
open MellinOddRRAllOddFifthShellOptical (shiftedSource)
open MellinOddRRAllOddSecondShellOptical (raw0_product)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKChargeReadout (head₀)
noncomputable section

def ancestor (older:ℚ→ℕ→ℚ) (wave:ℚ→ℕ→ℕ→ℚ) (J:ℚ) (i k:ℕ):ℚ:=
  shapeProduct J k*older (J+2*k) i*wave (J+2*k) i k

def residual (r:ℕ) (raw:ℚ→ℚ) (older:ℚ→ℕ→ℚ) (wave:ℚ→ℕ→ℕ→ℚ) (J:ℚ):ℚ:=
  raw J-∑i∈range r,∑k∈range (r-i+1),ancestor older wave J i k

theorem abs_transfer (i J d L:ℕ) (v:ℚ)
    (T:transfer 3 i J d L=head₀ 3 i J*v):
    absTransfer i J d L=absHead i J*v:=by
  unfold absTransfer absHead
  rw [T]
  ring

theorem contribution (r i l k:ℕ) (older:ℚ→ℕ→ℚ) (wave:ℚ→ℕ→ℕ→ℚ)
    (H:solve i (l+k)*absHead i (2*(l+k))=rawSpin 0 (2*(l+k))*older (2*(l+k):ℕ) i)
    (T:absTransfer i (2*(l+k)) (r-i) (2*l)=absHead i (2*(l+k))*wave (2*(l+k):ℕ) i k):
    solve i (l+k)*absTransfer i (2*(l+k)) (r-i) (2*l)=
      rawSpin 0 (2*l)*ancestor older wave (2*l:ℕ) i k:=by
  rw [T,←mul_assoc,H,shiftedSource l k]
  unfold ancestor
  push_cast
  rw [show (2:ℚ)*((l:ℚ)+k)=2*l+2*k by ring]
  ring

theorem numerator (r l:ℕ) (raw:ℚ→ℚ) (older:ℚ→ℕ→ℚ) (wave:ℚ→ℕ→ℕ→ℚ)
    (S:rawSpin r (2*l)=rawSpin 0 (2*l)*raw (2*l:ℕ))
    (H:∀i∈range r,∀k∈range (r-i+1),
      solve i (l+k)*absHead i (2*(l+k))=rawSpin 0 (2*(l+k))*older (2*(l+k):ℕ) i)
    (T:∀i∈range r,∀k∈range (r-i+1),
      absTransfer i (2*(l+k)) (r-i) (2*l)=absHead i (2*(l+k))*wave (2*(l+k):ℕ) i k):
    solve r l*absHead r (2*l)=rawSpin 0 (2*l)*residual r raw older wave (2*l:ℕ):=by
  rw [solve,div_mul_cancel₀ _ (head_pos r (2*l)).ne']
  have E:(∑i:Fin r,∑k∈range (r-i.val+1),solve i.val (l+k)*
      absTransfer i.val (2*(l+k)) (r-i.val) (2*l))=
      rawSpin 0 (2*l)*(∑i∈range r,∑k∈range (r-i+1),ancestor older wave (2*l:ℕ) i k):=by
    rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>∑k∈range (r-i+1),ancestor older wave (2*l:ℕ) i k),mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    exact contribution r i.val l k older wave (H i.val (mem_range.mpr i.isLt) k hk)
      (T i.val (mem_range.mpr i.isLt) k hk)
  rw [E,S]
  unfold residual
  ring

theorem optical (r l:ℕ) (raw:ℚ→ℚ) (older:ℚ→ℕ→ℚ) (wave:ℚ→ℕ→ℕ→ℚ)
    (rh tree:ℚ)
    (S:rawSpin r (2*l)=rawSpin 0 (2*l)*raw (2*l:ℕ))
    (H:∀i∈range r,∀k∈range (r-i+1),
      solve i (l+k)*absHead i (2*(l+k))=rawSpin 0 (2*(l+k))*older (2*(l+k):ℕ) i)
    (T:∀i∈range r,∀k∈range (r-i+1),
      absTransfer i (2*(l+k)) (r-i) (2*l)=absHead i (2*(l+k))*wave (2*(l+k):ℕ) i k)
    (B:residual r raw older wave (2*l:ℕ)=rh*tree)
    (A:absHead r (2*l)=absHead 0 (2*l)*rh)
    (P:prediction r l=prediction 0 l*tree):
    solve r l=prediction r l:=by
  have E:=numerator r l raw older wave S H T
  rw [B,raw0_product] at E
  apply mul_right_cancel₀ (head_pos r (2*l)).ne'
  rw [E,P,A]
  ring

#print axioms numerator
#print axioms optical
end
end AdS4CFT3.MellinOddRRAllOddUniversalOpticalAssembly
