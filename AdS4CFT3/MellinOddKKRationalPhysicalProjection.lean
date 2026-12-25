import AdS4CFT3.MellinOddKKCollinearBandProjection
import AdS4CFT3.MellinOddKKRationalDescendantCollinearExpansion
/-!
# Explicit collinear spin transfer of the full physical Ward blocks at all p>1

The upper spin bound L≤J after exact collinear projection is distinct
from the proven lower Taylor-band cutoff. It follows from the
finite standard-block expansion, not from a restriction of the
unprojected Taylor polynomial. Charge dependence remains exact.
-/
namespace AdS4CFT3.MellinOddKKRationalPhysicalProjection
open MellinOddKKChargeReadout (a₀ block₀)
open MellinOddKKClosedCollinearProjection (project)
open MellinOddKKRationalDescendantCollinearExpansion (base low weight physical)
open MellinOddKKCollinearBandProjection (band project_band)
noncomputable section

def transfer (p:ℚ) (i J d L:ℕ):ℚ:=band (low J d) J (weight p i J d) L

theorem actual {p:ℚ} (hp:1<p) (i J d:ℕ):
    project (base p i d) (block₀ p i J d)=transfer p i J d:=by
  funext L
  have HA:1/2<base p i d:=by
    unfold base a₀;linarith [Nat.cast_nonneg (α:=ℚ) i,Nat.cast_nonneg (α:=ℚ) d]
  have C:block₀ p i J d=fun n=>∑k∈Finset.range (J-low J d+1),
      weight p i J d k*MellinOddKKPhysicalCollinearKernel.kernel (base p i d) (low J d+k) n:=
    funext (physical hp i J d)
  rw [C];exact project_band HA (Nat.sub_le ..) _ _

theorem high {p:ℚ} (hp:1<p) (i J d L:ℕ) (H:J<L):
    project (base p i d) (block₀ p i J d) L=0:=by
  rw [actual hp];unfold transfer band;rw [ite_eq_right (by omega)]

theorem low_zero {p:ℚ} (hp:1<p) (i J d L:ℕ) (H:L+2*d<J):
    project (base p i d) (block₀ p i J d) L=0:=by
  rw [actual hp];unfold transfer band low;rw [ite_eq_right (by omega)]

#print axioms actual
end
end AdS4CFT3.MellinOddKKRationalPhysicalProjection
