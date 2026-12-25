import AdS4CFT3.MellinOddKKCollinearDirectIncoming
import AdS4CFT3.MellinOddKKCollinearDirectCrossing
import AdS4CFT3.MellinOddKKRationalLeadingWardColumn
/-!
# All true threshold primaries, at all regular rational external charges

The two original incoming and reflected AdS4 Mellin sources were
expanded independently at arbitrary charge. This proof does not
reuse the old optical interpolation and does not use the conjectural
source-subtracted values on higher radial rows. The external Ward
head, fixed by the original 22pp normalization, is divided only
after its positivity is checked.
-/
namespace AdS4CFT3.MellinOddKKFullLeadingPrimary
open Finset
open MellinOddKKChargeReadout (source₀ head₀ a₀ B₀ ward₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKLeadingBarnesSource (reflect incoming symmetric original)
open MellinOddKKCollinearDirectIncoming (weight signed jets)
open MellinOddKKCollinearDirectCrossing (reflected)
open MellinOddKKCollinearSourceRecovery (expand actual_row)
noncomputable section

def physical (A:ℚ) (j:ℕ):ℚ:=((1+(-1:ℚ)^j)/2)*weight A j

theorem even (A:ℚ) (j:ℕ):physical A (2*j)=weight A (2*j):=by unfold physical;rw [pow_mul];norm_num
theorem odd (A:ℚ) (j:ℕ):physical A (2*j+1)=0:=by unfold physical;rw [pow_succ,pow_mul];norm_num

theorem source {p:ℚ} (hp:1<p):expand (a₀ p) (physical (a₀ p))=source₀ p 0:=by
  let A:=a₀ p
  have ha:1/2<A:=by unfold A a₀;linarith
  have B:B₀ p=A-1/2:=by unfold A B₀ a₀;ring
  rw [original,B,←jets ha]
  funext n
  change expand A (physical A) n=(reflect A (expand A (signed A)) n+expand A (signed A) n)/2
  rw [reflected (by linarith:0<A)]
  unfold expand;rw [←sum_add_distrib,sum_div];apply sum_congr rfl;intro j hj
  have S:(-1:ℚ)^j*(-1)^j=1:=by rw [←mul_pow];norm_num
  unfold physical signed
  linear_combination (norm:=ring) -(weight A j*MellinOddKKPhysicalCollinearKernel.kernel A j n/2)*S

theorem head_pos {p:ℚ} (hp:1<p) (j:ℕ):0<head₀ p 0 j:=by
  have P:0<p:=by linarith
  have W (k:ℕ):0<ward₀ p k:=by unfold ward₀;positivity [sub_pos.mpr hp]
  unfold head₀;simp only [Nat.cast_zero,mul_zero,add_zero,Nat.zero_add,Nat.zero_mul]
  exact div_pos (mul_pos (positive (by norm_num) j) (W j)) (by positivity [W 0])

theorem measured {p:ℚ} (hp:1<p) (l:ℕ):
    MellinOddKKChargeReadout.spectrum p 0 l=weight (a₀ p) (2*l)/head₀ p 0 (2*l):=by
  have H (j n:ℕ):MellinOddKKChargeReadout.block₀ p 0 j 0 n=
      head₀ p 0 j*MellinOddKKPhysicalCollinearKernel.kernel (a₀ p) j n:=by
    simpa only [Nat.cast_zero,add_zero] using MellinOddKKRationalLeadingWardColumn.physical hp 0 j n
  rw [actual_row p (physical (a₀ p)) (odd _) H (fun j=>(head_pos hp (2*j)).ne') (source hp),even]

theorem positive_primary {p:ℚ} (hp:1<p) (l:ℕ):0<MellinOddKKChargeReadout.spectrum p 0 l:=by
  rw [measured hp];unfold weight
  have A:0<a₀ p:=by unfold a₀;linarith
  exact div_pos (div_pos (positive A _) (mul_pos (by positivity) (positive (by linarith) _))) (head_pos hp _)

#print axioms measured
#print axioms positive_primary
end
end AdS4CFT3.MellinOddKKFullLeadingPrimary
