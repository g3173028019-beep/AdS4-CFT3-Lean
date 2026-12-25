import AdS4CFT3.MellinOddKKSixthPhysicalWindowsCore
import AdS4CFT3.MellinOddKKSixthChargeUnits
/-!
# The seven original raw charge windows needed by the sixth mixed cut

At the charge supporting the j-th scalar bin only the triangle
q+l≤j is required, not every Ward moment through depth six. For a
single fixed-shell readout this uses 1+3+6+10+15+21+28=84 physical
four-point moments rather than seven full triangles. The weighted
primary is recovered before dividing by any normalization. Even a
vanishing source scale gives a unique zero finite response; only the
normalised optical detector needs the seven scales to be nonzero.
-/
namespace AdS4CFT3.MellinOddKKSixthPhysicalWindows
open Finset
open MellinOddKKChargeReadout (spectrum source₀ block₀ head₀)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSixthChargeUnits (observed Raw)
open MellinOddKKSixthSevenRawBins (measured)
noncomputable section


theorem weighted {D:ℕ} (small:D≤6) {p:ℚ} (reg:1<p) {A:ℝ} {Y:ℕ→ℕ→ℝ}
    (data:Window D p A Y) (q l:ℕ) (deg:q+l≤D):
    Y q l=A*(spectrum p q l:ℝ):=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q rad=>
    induction l using Nat.strong_induction_on with
    | ind l ang=>
      have lower (i:Fin q) (j:Fin (l+(q-i.val)+1)):Y i j=A*(spectrum p i j:ℝ):=
        rad i i.isLt j (by have:=i.isLt;have:=j.isLt;omega)
      have same (j:Fin l):Y q j=A*(spectrum p q j:ℝ):=
        ang j j.isLt (by have:=j.isLt;omega)
      have E:=data q l deg
      rw [MellinOddKKSixthFiniteSource.built reg 6 q l (by omega) (by omega)] at E
      simp only [mul_add,Finset.mul_sum,←mul_assoc,lower,same] at E
      have head:(head₀ p q (2*l):ℝ)≠0:=by exact_mod_cast MellinOddKKUndividedWardScore.no_head_zero reg q (2*l)
      exact (mul_right_cancel₀ head (add_left_cancel E)).symm

theorem zero_response {D:ℕ} (small:D≤6) {p:ℚ} (reg:1<p) {Y:ℕ→ℕ→ℝ} (data:Window D p 0 Y)
    (q l:ℕ) (deg:q+l≤D):Y q l=0:=by simpa using weighted small reg data q l deg

def Inputs (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (b:ℕ):Prop:=
  ∀j:Fin 7,Window j.val (oddCharge (b+(6-j.val))) (A (b+(6-j.val))) (Y (b+(6-j.val)))
def Nonzero (A:ℕ→ℝ) (b:ℕ):Prop:=∀j:Fin 7,A (b+(6-j.val))≠0

theorem contained (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ)
    (H:∀k,Raw (oddCharge k) (A k) (Y k)) (b:ℕ):Inputs A Y b:=by
  intro j q l deg;exact H _ q l (by have:=j.isLt;omega)
theorem count:
    (∑j∈range 7,∑q∈range (j+1),(j-q+1))=84:=by decide +kernel

theorem calibrated (A:ℕ→ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (b:ℕ) (nz:Nonzero A b)
    (data:Inputs A Y b):observed A Y b=(measured b:ℝ):=by
  unfold observed measured MellinOddKKSeventhStaggeredReadout.stencil;push_cast
  congr 1
  · congr 1;ring
  · apply sum_congr rfl;intro j hj
    have H:j<7:=mem_range.mp hj
    let i:Fin 7:=⟨j,H⟩
    have reg:1<oddCharge (b+(6-j)):=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) (b+(6-j))]
    have eq:=weighted (D:=j) (by omega) reg (data i) j 0 (by omega)
    have Z:=nz i
    change A (b+(6-j))≠0 at Z
    change Y (b+(6-j)) j 0=A (b+(6-j))*(spectrum (oddCharge (b+(6-j))) j 0:ℝ) at eq
    rw [eq,mul_div_cancel_left₀ _ Z]
#print axioms weighted
#print axioms calibrated
end
end AdS4CFT3.MellinOddKKSixthPhysicalWindows
