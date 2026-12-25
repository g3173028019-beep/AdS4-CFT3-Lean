import AdS4CFT3.MellinOddKKDepthNormalizedColumn
import AdS4CFT3.MellinOddKKClosedRadialBands
/-!
# Depth-normalized rational pivot of the actual even descendant band

The original Taylor column is evaluated by the new common-envelope
factorization. Its q-independent Ward head is moved outside the
unit triangular even pivot. Every remaining radial prefactor and
marked polynomial coefficient is computed using depth-bounded
products; the kernel's Taylor displacement is at most 2d.
This is an alternative exact evaluation of the same physical
block, not a new source or an angular truncation.
-/
namespace AdS4CFT3.MellinOddKKDepthNormalizedPivot
open Finset
open MellinOddKKChargeReadout (a₀ head₀ block₀)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKDepthNormalizedColumn (observation)
open MellinOddKKEvenBandPivot (pivot)
open MellinOddKKRationalDescendantCollinearExpansion (base)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def normalized (p i j d n:ℕ):ℚ:=
  let A:=a₀ (p:ℚ)+i;let J:=2*j;let s:=J-2*d
  if s≤n then kernel (A+d) s n*observation A J d (n-s) else 0

theorem normalized_exact (p i j d n:ℕ):
    block₀ p i (2*j) d n=head₀ p i (2*j)*normalized p i j d n:=by
  let s:=2*j-2*d
  let A:=a₀ (p:ℚ)+i
  unfold normalized
  change _=head₀ p i (2*j)*(if s≤n then kernel (A+d) s n*
      observation A (2*j) d (n-s) else 0)
  by_cases N:s≤n
  · rw [ite_eq_left N]
    have H:=MellinOddKKDepthNormalizedColumn.actual p i j d (n-s)
    dsimp only at H
    have E:((↑((p:ℤ)+4+2*i):ℚ)/2)=A:=by unfold A a₀;push_cast;ring
    rw [E,show 2*j-2*d=s by rfl,Nat.add_sub_of_le N] at H
    rw [H]
    ring
  · rw [ite_eq_right N,mul_zero]
    exact MellinOddKKPhysicalWardSpinBand.absent p i (2*j) d n (by unfold s at N;omega)

theorem pivot_scalar (A c:ℚ) (s:ℕ) (f:ℕ→ℚ) (k:ℕ):
    pivot A s (fun n=>c*f n) k=c*pivot A s f k:=by
  induction k using Nat.strong_induction_on with
  | ind k ih=>
    rw [pivot,pivot]
    have H:(∑j:Fin k,pivot A s (fun n=>c*f n) j.val*kernel A (s+2*j.val) (s+2*k))=
        c*∑j:Fin k,pivot A s f j.val*kernel A (s+2*j.val) (s+2*k):=by
      rw [mul_sum];apply sum_congr rfl;intro j hj
      rw [ih j.val j.isLt];ring
    rw [H];ring

def computed (p i j d l:ℕ):ℚ:=
  if j-d≤l ∧ l≤j then head₀ p i (2*j)*
    pivot (base p i d) (2*(j-d)) (normalized p i j d) (l-(j-d))
  else 0

theorem exact (p i j d l:ℕ) (hp:1<(p:ℚ)):
    computed p i j d l=transfer p i (2*j) d (2*l):=by
  rw [←MellinOddKKEvenBandPivot.block_exact p i j d l hp]
  unfold computed MellinOddKKEvenBandPivot.block
  split_ifs with H
  · have B:MellinOddKKFastWardFiniteBand.block p i (2*j) d=
        fun n=>head₀ p i (2*j)*normalized p i j d n:=by
      funext n
      rw [←MellinOddKKFastWardFiniteBand.exact_block,MellinOddKKIntegerReplay.block_exact,
        normalized_exact]
    rw [B,pivot_scalar]
  · rfl

#print axioms exact
end
end AdS4CFT3.MellinOddKKDepthNormalizedPivot
