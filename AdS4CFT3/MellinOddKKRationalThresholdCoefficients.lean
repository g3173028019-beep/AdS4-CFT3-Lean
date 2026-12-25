import AdS4CFT3.MellinOddKKFullLeadingPrimary
import AdS4CFT3.MellinOddKKPrimaryWardGammaRatio
/-!
# The actual leading 22pp tree OPE and its neighboring physical spins

The radial-index zero unprotected primary is normalized relative
to its scalar. The exact all-p formula is continuous-charge algebra;
only the physical integral KK charges are operator labels. Its
even-spin recursion is presented without taking a ratio to a
projected-out odd-spin correlator.
-/
namespace AdS4CFT3.MellinOddKKRationalThresholdCoefficients
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryWardGammaRatio (core amplitude)
noncomputable section

theorem threshold {p:ℚ} (hp:1<p) (l:ℕ):spectrum p 0 l=core (p/2) (2*l):=by
  rw [MellinOddKKFullLeadingPrimary.measured hp,amplitude hp]

def ratio (x:ℚ) (j:ℕ):ℚ:=((j:ℚ)+1)*(x+j)/((1/2+j)*(x+1/2+j))

theorem consecutive (x:ℚ) (j:ℕ):core x (j+1)=core x j*ratio x j:=by
  unfold core ratio;rw [Nat.factorial_succ];simp only [poch,Nat.cast_mul,Nat.cast_succ]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

theorem neighboring {p:ℚ} (hp:1<p) (l:ℕ):
    spectrum p 0 (l+1)=spectrum p 0 l*ratio (p/2) (2*l)*ratio (p/2) (2*l+1):=by
  rw [threshold hp,threshold hp,show 2*(l+1)=2*l+1+1 by omega,consecutive,consecutive]

theorem ratio_gt {x:ℚ} (hx:1/2<x) (j:ℕ):1<ratio x j:=by
  have J:0≤(j:ℚ):=Nat.cast_nonneg _
  have D:0<(1/2+(j:ℚ))*(x+1/2+j):=by apply mul_pos <;> linarith
  unfold ratio;apply (lt_div_iff₀ D).mpr
  nlinarith

theorem increasing {p:ℚ} (hp:1<p):StrictMono (spectrum p 0):=by
  apply strictMono_nat_of_lt_succ;intro l
  rw [neighboring hp]
  have H:=MellinOddKKFullLeadingPrimary.positive_primary hp l
  have A:=ratio_gt (show 1/2<p/2 by linarith) (2*l)
  have B:=ratio_gt (show 1/2<p/2 by linarith) (2*l+1)
  calc
    _ < spectrum p 0 l*ratio (p/2) (2*l):=lt_mul_of_one_lt_right H A
    _ < _:=lt_mul_of_one_lt_right (mul_pos H (by linarith)) B

#print axioms threshold
#print axioms neighboring
end
end AdS4CFT3.MellinOddKKRationalThresholdCoefficients
