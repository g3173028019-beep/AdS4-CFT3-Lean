import AdS4CFT3.MellinOddKKCollinearBandProjection
import AdS4CFT3.MellinOddKKCompleteDescendantCollinearExpansion
/-!
# Spectral support and transfer matrix of every full original descendant

Instead of computing original angular nodes and subtracting every
column independently, apply the uniform exact collinear projector
to a true descendant: it recovers the explicit finite coefficient
from the previously derived low-degree polynomial basis. The
projected weight is identically zero outside s≤L≤J, where
s=max(0,J−2d). This is an all-spin selection statement on the
properly amputated descendant, not a claim about unprojected jets.
-/
namespace AdS4CFT3.MellinOddKKPhysicalDescendantProjection
open Finset
open MellinOddKKClosedCollinearProjection (project one linear finite_sum)
open MellinOddKKCompleteDescendantCollinearExpansion (base low weight physical)
open MellinOddKKIntegerReplay (block)
noncomputable section

def transfer (p i J d L:ℕ):ℚ:=
  if low J d≤L ∧ L≤J then weight p i J d (L-low J d) else 0

theorem actual (p i J d:ℕ):
    project (base p i d) (block p i J d)=transfer p i J d:=by
  funext L
  have HA:1/2<base p i d:=by
    have P:0≤(p:ℚ):=Nat.cast_nonneg _
    have I:0≤(i:ℚ):=Nat.cast_nonneg _
    have D:0≤(d:ℚ):=Nat.cast_nonneg _
    unfold base;push_cast;linarith
  have C:block p i J d=fun n=>∑k∈range (J-low J d+1),
      weight p i J d k*MellinOddKKPhysicalCollinearKernel.kernel (base p i d) (low J d+k) n:=
    funext (physical p i J d)
  rw [C]
  exact MellinOddKKCollinearBandProjection.project_band HA (Nat.sub_le ..) (weight p i J d) L

theorem below (p i J d L:ℕ) (H:L+2*d<J):
    project (base p i d) (block p i J d) L=0:=by
  rw [actual];unfold transfer low;rw [ite_eq_right (by omega)]

theorem above (p i J d L:ℕ) (H:J<L):
    project (base p i d) (block p i J d) L=0:=by
  rw [actual];unfold transfer;rw [ite_eq_right (by omega)]

#print axioms actual
end
end AdS4CFT3.MellinOddKKPhysicalDescendantProjection
