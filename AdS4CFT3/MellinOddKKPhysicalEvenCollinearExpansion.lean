import AdS4CFT3.MellinOddKKRationalPhysicalProjection
import AdS4CFT3.MellinOddKKCollinearProjectedParity
/-!
# Exactly d+1 or fewer even collinear waves for a physical even-spin descendant

Once crossing is diagonal in the proven closed projector, every
odd collinear weight of the actual even-spin descendant is zero.
The finite expansion therefore keeps only the even spin labels in
the complete allowed band. This is the actual 3d physical Ward
column (all rational p>1), not a truncation or moment fit.
-/
namespace AdS4CFT3.MellinOddKKPhysicalEvenCollinearExpansion
open Finset
open MellinOddKKChargeReadout (block₀)
open MellinOddKKRationalDescendantCollinearExpansion (base low weight physical)
open MellinOddKKRationalPhysicalProjection (transfer actual)
open MellinOddKKCollinearBandProjection (band)
open MellinOddKKCollinearProjectedParity (even_descendant)
open MellinOddKKPhysicalCollinearKernel (kernel)
noncomputable section

theorem even_sum (f:ℕ→ℚ) (m:ℕ) (H:∀j<m,f (2*j+1)=0):
    ∑j∈range (2*m+1),f j=∑j∈range (m+1),f (2*j):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    calc
      _=(∑j∈range (2*m+1),f j)+f (2*(m+1)):=by
        conv_lhs=>rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,sum_range_succ,sum_range_succ,
          H m (by omega),add_zero,show 2*m+1+1=2*(m+1) by omega]
      _=_:=by
        rw [ih (fun j hj=>H j (by omega))]
        exact (sum_range_succ (fun j=>f (2*j)) (m+1)).symm

theorem parity_weight {p:ℚ} (hp:1<p) (i j d k:ℕ) (K:k<min j d):
    weight p i (2*j) d (2*k+1)=0:=by
  have S:low (2*j) d=2*(j-d):=by unfold low;omega
  have Q:transfer p i (2*j) d (low (2*j) d+(2*k+1))=weight p i (2*j) d (2*k+1):=by
    unfold transfer band;rw [ite_eq_left (by rw [S];omega),show low (2*j) d+(2*k+1)-low (2*j) d=2*k+1 by omega]
  rw [←Q,←actual hp i (2*j) d,S,
    show 2*(j-d)+(2*k+1)=2*(j-d+k)+1 by omega]
  exact even_descendant hp i j d _

theorem physical_even {p:ℚ} (hp:1<p) (i j d n:ℕ):
    block₀ p i (2*j) d n=
      ∑k∈range (min j d+1),weight p i (2*j) d (2*k)*
        kernel (base p i d) (2*(j-d+k)) n:=by
  rw [physical hp]
  have S:low (2*j) d=2*(j-d):=by unfold low;omega
  have D:2*j-low (2*j) d+1=2*(min j d)+1:=by rw [S];omega
  rw [D,even_sum]
  · apply sum_congr rfl;intro k hk
    rw [S,show 2*(j-d)+2*k=2*(j-d+k) by omega]
  · intro k hk;rw [parity_weight hp i j d k hk,zero_mul]

#print axioms physical_even
end
end AdS4CFT3.MellinOddKKPhysicalEvenCollinearExpansion
