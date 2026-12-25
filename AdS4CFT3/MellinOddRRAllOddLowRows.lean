import AdS4CFT3.MellinOddRRAllOddRawSpinParity
import AdS4CFT3.MellinOddRRAllOddReciprocalProjector
/-!
# Actual low-shell RR rational one-orientation rows as reciprocal kernels

The finite exact bulk angular rows at r=0 and r=1
factor into the current physical collinear hypergeometric
row times two and three reciprocals respectively. These
identities hold for every Taylor index n; they permit
closed spin projection before the next physical
descendant subtraction.
-/
namespace AdS4CFT3.MellinOddRRAllOddLowRows
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddRROddSevenCollinearInverse (factorial_rise)
open MellinOddRRAllOddResultRational (Q b commonQ tailQ value0Q value1Q)
open MellinOddRRAllOddCrossedJets (row)
open MellinOddRRAllOddBarnesCrossingKernel (aQ)
open MellinOddRRAllOddReciprocalProjector (raw B)
noncomputable section

theorem common_shift (r n:ℕ):commonQ r n=commonQ r 0*poch (aQ r) n^2:=by
  unfold commonQ aQ
  rw [show r+n+3=(r+3)+n by omega,append (1/2:ℚ) (r+3) n]
  push_cast
  norm_num only [Nat.zero_add,add_zero]
  rw [show (1/2:ℚ)+((r:ℚ)+3)=r+7/2 by ring]
  ring

theorem tail_factor (a b n:ℕ):tailQ a (b+n)=
    (a.factorial:ℚ)/((b.factorial:ℚ)*poch ((b:ℚ)+1) n*((b:ℚ)+n-a)):=by
  unfold tailQ
  rw [factorial_rise b n]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  have P:(b.factorial:ℚ)≠0:=by positivity
  field_simp [P] <;> ring

def K₀ :ℚ:=42525/32768
def K₁ :ℚ:=1488375/1048576

theorem zero (n:ℕ):
    row 0 n=K₀*(4*raw (7/2) 4 n+3*raw (7/2) 5 n):=by
  unfold row Q value0Q b K₀ raw B
  norm_num only [Nat.mul_zero,zero_add]
  rw [common_shift,tail_factor 1 5 n,tail_factor 0 5 n]
  unfold commonQ aQ MellinOddRRAllOddResultRational.half
  norm_num [poch,Nat.factorial]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem one (n:ℕ):
    row 1 n=K₁*(155*raw (9/2) 7 n+126*raw (9/2) 6 n+32*raw (9/2) 5 n):=by
  unfold row Q value1Q b K₁ raw B
  norm_num only [Nat.mul_one,one_mul,show 2*1+5=7 by decide]
  rw [common_shift,tail_factor 0 7 n,tail_factor 1 7 n,tail_factor 2 7 n]
  unfold commonQ aQ MellinOddRRAllOddResultRational.half
  norm_num [poch,Nat.factorial]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms zero
#print axioms one
end
end AdS4CFT3.MellinOddRRAllOddLowRows
