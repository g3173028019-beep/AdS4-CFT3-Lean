import AdS4CFT3.D4FluxOppositePairPurity
import AdS4CFT3.D4FluxAbelianFirstIndexCharacter

/-! # First nonfactorizing SU(2)×SU(2) trace for opposite monopoles

At matched cocharges (a,−b) with a,b,k positive, the two vector
numerator signs multiply to +1. The unique crossing flow leaves
ka−1 scalar doublets on the positive line and kb−1 conjugate
doublets on the negative line. Four phase integrals and the two
flavor-occupation sums give χ_{ka−1}(r)χ_{kb−1}(s). This is the
first deviation from independent colors; no full-index equality
with a boundary Hilbert space is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxOppositePairSignedIndex
open MeasureTheory
open D4FluxRankTwoGroundTransport (balanced bit)
open D4FluxFullIndexGroundGap (difference)
open D4FluxRankTwoFirstCrossPurity (roots)
open D4FluxOppositePairPurity (chosen forward backward exists_flow)
open D4FluxRankTwoHolonomyIntegrand (raw C integral)
open D4FluxIndexHaarProjection (probability)
open D4FluxRankTwoGroundCharacter (chi dimension)
open D4FluxAbelianFirstIndexCharacter (orientationWeight)
def harmonic (p:ℕ) (r:ℂ) (u:Fin (p+1)):ℂ:=orientationWeight r u.val (p-u.val)
theorem flavor (p:ℕ) (r:ℂ):(∑u,harmonic p r u)=chi p r:=D4FluxAbelianFirstIndexCharacter.forward p r
def colors (k a b:ℕ):=difference (forward (k*a)) (backward (k*b))
theorem constraint {k a b:ℕ} (K:0<k) (A:0<a) (B:0<b):balanced k (-b) 0 (a+b) chosen (colors k a b) := by
  have P:(1:ℤ)≤(k:ℤ)*a:=by exact_mod_cast Nat.mul_pos K A
  have Q:(1:ℤ)≤(k:ℤ)*b:=by exact_mod_cast Nat.mul_pos K B
  have h:(1:ℤ)≤(a:ℤ)+b:=by omega
  have R:=exists_flow (k:ℤ) (-b) (a+b) h (by simpa using P) (by simpa using Q)
  simpa [colors] using R.2.2.1
def projected (k a b:ℕ) (r s:ℂ):ℂ:=
  ∑u:Fin (k*a-1+1),∑v:Fin (k*b-1+1),(-1:ℂ)^(roots chosen).toNat*
    harmonic (k*a-1) r u*harmonic (k*b-1) s v*
      ∫x,raw k (-b) 0 (a+b) chosen (colors k a b) x ∂probability C
theorem first_crossing {k a b:ℕ} (K:0<k) (A:0<a) (B:0<b) (r s:ℂ):
    projected k a b r s=chi (k*a-1) r*chi (k*b-1) s := by
  unfold projected;simp only [integral,if_pos (constraint K A B),mul_one]
  have S:(-1:ℂ)^(roots chosen).toNat=1:=by norm_num [roots,chosen,bit]
  simp only [S,one_mul];simp_rw [←Finset.mul_sum,flavor];rw [←Finset.sum_mul,flavor]
theorem unrefined {k a b:ℕ} (K:0<k) (A:0<a) (B:0<b):projected k a b 1 1=(k*a:ℕ)*(k*b:ℕ) := by
  rw [first_crossing K A B,dimension,dimension]
  have P:k*a-1+1=k*a:=by have z:=Nat.mul_pos K A;omega
  have Q:k*b-1+1=k*b:=by have z:=Nat.mul_pos K B;omega
  push_cast [P,Q];norm_num [P,Q]
end AdS4CFT3.D4FluxOppositePairSignedIndex
#print axioms AdS4CFT3.D4FluxOppositePairSignedIndex.first_crossing
