import AdS4CFT3.D4FluxActualOrdinaryHaarDeckRank
import AdS4CFT3.D4FluxActualTransverseHaarDeckRank
import AdS4CFT3.D4FluxActualFermionLevelArithmetic

/-! # True six physical fermionic angular lens branch count

Use the actual ordinary and transverse physical finite Haar
images selected by the true geometric spin/vector Hopf
character. Their component ranks were independently derived
from genuine scalar harmonic ranks, genuine D/slash and
tangency Fischer sequences, and faithful field restriction.
At each common KK level the six actual angular ranks appear
with the standard external on-shell helicity counts, including
the massless gravitino shortening and absent negative-degree
branches. No assertion of full nonlinear supersymmetry or
arbitrary admissibility of twisted spin character m is made.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSixFermionHaarLensCount
open D4FluxActualOrdinaryHaarDeckRank (lensOrdinary exact_lens_ordinary_rank)
open D4FluxActualTransverseHaarDeckRank (lensTransverse exact_lens_transverse_rank)
open D4FluxActualMonogenicDeckFischerRank (monogenicMultiplicity)
open D4FluxActualTransverseDeckTangencyRank (transverseMultiplicity)
open D4FluxActualFermionLevelArithmetic (polarRS)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

def ordinaryRank (b:Bool) (p k:ℕ) (m:ℤ) (s:Bool):ℚ:=
  Module.finrank ℂ (lensOrdinary b p k m s)
def transverseRank (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (s:Bool):ℚ:=
  Module.finrank ℂ (lensTransverse b p k hk m s)

theorem ordinary_exact (b:Bool) (p k:ℕ) (hk:0<k) (m:ℤ) (s:Bool):
    ordinaryRank b p k m s=monogenicMultiplicity k m p (if s then !b else b):=by
  unfold ordinaryRank
  rw [exact_lens_ordinary_rank b p k hk m s]

theorem transverse_exact (b:Bool) (p k:ℕ) (hp:0<p) (hk:0<k) (m:ℤ) (s:Bool):
    transverseRank b p k hk m s=transverseMultiplicity (if s then !b else b) p k m:=by
  unfold transverseRank
  rw [exact_lens_transverse_rank b p k hp hk m s]

/-- True physical finite angular state count including standard
external local propagation polarizations. -/
def physicalLensFermion (b:Bool) (N k:ℕ) (hk:0<k) (m:ℤ):ℚ:=
  polarRS N*ordinaryRank b N k m false+
    (if 1≤N then 4*ordinaryRank b (N-1) k m true else 0)+
    2*ordinaryRank b (N+1) k m true+
    (if 1≤N then 2*transverseRank b N k hk m true else 0)+
    (if 2≤N then 2*transverseRank b (N-1) k hk m false else 0)+
    (if 2≤N then 2*ordinaryRank b (N-2) k m false else 0)

def exactMultiplicity (b:Bool) (N k:ℕ) (m:ℤ):ℚ:=
  polarRS N*(monogenicMultiplicity k m N b:ℚ)+
    (if 1≤N then 4*(monogenicMultiplicity k m (N-1) (!b):ℚ) else 0)+
    2*(monogenicMultiplicity k m (N+1) (!b):ℚ)+
    (if 1≤N then 2*(transverseMultiplicity (!b) N k m:ℚ) else 0)+
    (if 2≤N then 2*(transverseMultiplicity b (N-1) k m:ℚ) else 0)+
    (if 2≤N then 2*(monogenicMultiplicity k m (N-2) b:ℚ) else 0)

theorem exact_six_physical_lens_count (b:Bool) (N k:ℕ) (hk:0<k) (m:ℤ):
    physicalLensFermion b N k hk m=exactMultiplicity b N k m:=by
  unfold physicalLensFermion exactMultiplicity
  simp only [ordinary_exact b _ k hk m,Bool.false_eq_true,if_false,if_true]
  by_cases H:2≤N
  · have A:1≤N:=by omega
    simp only [if_pos H,if_pos A,transverse_exact b N k (by omega) hk m true,
      transverse_exact b (N-1) k (by omega) hk m false,Bool.false_eq_true,if_false,if_true]
  · by_cases A:1≤N
    · simp only [if_neg H,if_pos A,transverse_exact b N k (by omega) hk m true,if_true]
    · simp only [if_neg H,if_neg A]

end D4FluxActualSixFermionHaarLensCount
#print axioms AdS4CFT3.D4FluxActualSixFermionHaarLensCount.exact_six_physical_lens_count
