import AdS4CFT3.MellinOddKKMarkedSpinTriangle
import AdS4CFT3.MellinOddKKDescendantReducedNode
import AdS4CFT3.MellinOddKKIntegratedDescendantShell
/-!
# General descendant spin band from the original clipped Mack kernel

At fixed r every mark obeys j≤2(d−r), leaving a Newton difference
of order J−2r−j. Thus n+2d<J forces the block to vanish at every
radial summand separately. In particular the triangle truncation
in the original Ward equations omits no higher-spin primary.
The nonvanishing entries are evaluated from an explicit finite
Barnes–Pochhammer contraction rather than sampled high-degree nodes.
-/
namespace AdS4CFT3.MellinOddKKBandLimitedDescendant
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (newton₀ head₀ mag₀)
open MellinOddKKMixedLegBarnesMoment (RisingBasis measure)
open MellinOddKKDescendantColumnMarker (delta)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKDescendantMarkedShell (contracted readout)
open MellinOddKKDescendantFourLegFactor (scale)
open MellinOddKKDescendantColumnReadout (two)
open MellinOddKKMarkedSpinTriangle (projection physical)
open MellinOddKKIntegerAngular (shell denom)
open MellinOddKKIntegerReplay (radial block)
noncomputable section

def coeff (M D j:ℕ) (z:ℚ):ℚ:=(M.choose j:ℚ)*delta (profile z M D) j

def marked (M D n:ℕ) (z T A:ℚ):ℚ:=
  ∑j∈range (min M (2*D)+1),coeff M D j z*projection A T M j n

theorem expand (M D:ℕ) (z T A:ℚ):
    (fun m:ℕ=>contracted M D z T (A+m) (-m))=
      ∑j∈range (min M (2*D)+1),coeff M D j z • (fun m:ℕ=>two M j T (A+m) (-m)):=by
  funext m;simp only [contracted,coeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem integrate {A:ℚ} (h:0<A) {J:ℕ} (B:RisingBasis J) (M D n:ℕ) (z T:ℚ) (H:M≤J):
    measure A n J (fun m:ℕ=>contracted M D z T (A+m) (-m))=marked M D n z T A:=by
  rw [expand];simp only [map_sum,map_smul,smul_eq_mul,marked]
  apply sum_congr rfl;intro j hj
  rw [physical h B T M j n H (by have:=mem_range.mp hj;omega)]

theorem physical_shell {V:ℤ} (hV:1<V) (J d r n:ℕ) (hr:2*r≤J) (rd:r≤d) (B:RisingBasis J):
    let A:ℚ:=(V:ℚ)/2;let u:=((V:ℚ)-1)/2
    measure (A+d) n J (fun m=>(shell V J d m r:ℚ))=
      scale u A J r*marked (J-2*r) (d-r) n (A+r) (u+r) (A+d):=by
  let A:ℚ:=(V:ℚ)/2;let u:=((V:ℚ)-1)/2
  have C:(fun m=>(shell V J d m r:ℚ))=scale u A J r •
      (fun m:ℕ=>contracted (J-2*r) (d-r) (A+r) (u+r) ((A+d)+m) (-m)):=by
    funext m;exact readout hV J d m r hr rd
  have P:0<A+d:=by
    have h:1<(V:ℚ):=by exact_mod_cast hV
    unfold A;linarith [Nat.cast_nonneg (α:=ℚ) d]
  dsimp only;rw [C,map_smul,smul_eq_mul,integrate P B _ _ _ _ _ (by omega)]

def normal (p i J d n:ℕ):ℚ:=
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2;let u:=((V:ℚ)-1)/2
  head₀ p i J*mag₀ A J d*∑r∈range (min d (J/2)+1),radial V J d r/denom J r*
    (scale u A J r*marked (J-2*r) (d-r) n (A+r) (u+r) (A+d))

theorem original (p i J d n:ℕ) (B:RisingBasis J):block p i J d n=normal p i J d n:=by
  let V:ℤ:=(p:ℤ)+4+2*i
  have hv:1<V:=by unfold V;omega
  rw [MellinOddKKPrimaryBarnesOrthogonality.block_paired];try dsimp only
  rw [MellinOddKKIntegratedDescendantShell.node_sum];simp only [map_sum,map_smul,smul_eq_mul]
  unfold normal;try dsimp only;congr 1;apply sum_congr rfl;intro r hr
  have H:=mem_range.mp hr
  rw [physical_shell hv J d r n (by omega) (by omega) B]

theorem forbidden (p i J d n:ℕ) (B:RisingBasis J)
    (zero:∀A k,n<k→newton₀ (fun m=>poch (A+m) n) k=0) (gap:n+2*d<J):
    block p i J d n=0:=by
  rw [original p i J d n B];unfold normal;try dsimp only
  rw [sum_eq_zero];simp
  intro r hr;apply mul_eq_zero_of_right;apply mul_eq_zero_of_right
  unfold marked;apply sum_eq_zero;intro j hj
  have R:=mem_range.mp hr;have K:=mem_range.mp hj
  unfold projection;rw [zero _ _ (by omega),mul_zero,mul_zero,mul_zero]

#print axioms original
#print axioms forbidden
end
end AdS4CFT3.MellinOddKKBandLimitedDescendant
