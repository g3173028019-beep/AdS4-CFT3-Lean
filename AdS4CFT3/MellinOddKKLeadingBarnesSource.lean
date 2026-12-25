import AdS4CFT3.MellinOddKKChargeReadout
/-!
# All angular orders of the original leading odd-KK charge source

Before comparing the highest-spin edge with the independent crossed
Einstein contours, identify the actual q=0 input to the four-leg Mack
solver. All terms beyond the zero Barnes residue drop out at this
radial level, but its reflected angular Gauss column must still be
included. This identity holds at any rational external charge without
cancelling a denominator at a putative pole.
-/
namespace AdS4CFT3.MellinOddKKLeadingBarnesSource
open Finset
open MellinOddKKChargeReadout (source₀ U₀ B₀ a₀ residue₀ c₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeValuation (oddCharge)

def incoming (B A:ℚ) (n:ℕ):ℚ:=
  B*poch A n^2/((n.factorial:ℚ)*poch (2*B) n*(B+n))
def reflect (a:ℚ) (g:ℕ→ℚ) (n:ℕ):ℚ:=
  ∑k∈range (n+1),((-1:ℚ)^k*poch (a+k) (n-k)/((n-k).factorial:ℚ))*g k
def symmetric (a:ℚ) (g:ℕ→ℚ) (n:ℕ):ℚ:=(reflect a g n+g n)/2

theorem single (p:ℚ):residue₀ p 0 0=B₀ p:=by norm_num [residue₀,c₀,poch]
theorem base (p:ℚ) (n:ℕ):U₀ p 0 n=incoming (B₀ p) (a₀ p) n:=by
  have balance:2*a₀ p-1=2*B₀ p:=by unfold a₀ B₀;ring
  simp only [U₀,zero_add,range_one,sum_singleton,single,Nat.cast_zero,add_zero,sub_zero,balance]
  unfold incoming;ring
theorem original (p:ℚ):source₀ p 0=symmetric (a₀ p) (incoming (B₀ p) (a₀ p)):=by
  funext n
  simp only [source₀,symmetric,reflect,base,Nat.cast_zero,add_zero]
theorem parameters (b:ℕ):B₀ (oddCharge b)=(b:ℚ)+3 ∧ a₀ (oddCharge b)=(b:ℚ)+7/2:=by
  unfold B₀ a₀ oddCharge;constructor <;> ring
theorem charge (b:ℕ):source₀ (oddCharge b) 0=symmetric ((b:ℚ)+7/2) (incoming ((b:ℚ)+3) ((b:ℚ)+7/2)):=by
  rw [original,(parameters b).1,(parameters b).2]

/-- Applying any finite angular detector to the unoptimized source can
be performed separately on the original and reflected channel. This
is used by the signed all-spin collinear projection and does not
assume a primary spectrum. -/
theorem decompose (b n:ℕ) (weights:ℕ→ℚ):
    (∑k∈range (n+1),weights k*source₀ (oddCharge b) 0 k)=
      ((∑k∈range (n+1),weights k*reflect ((b:ℚ)+7/2) (incoming ((b:ℚ)+3) ((b:ℚ)+7/2)) k)+
       (∑k∈range (n+1),weights k*incoming ((b:ℚ)+3) ((b:ℚ)+7/2) k))/2 :=by
  rw [charge]
  simp only [symmetric,mul_div_assoc',mul_add]
  rw [←sum_div,sum_add_distrib]
#print axioms original
#print axioms charge
end AdS4CFT3.MellinOddKKLeadingBarnesSource
