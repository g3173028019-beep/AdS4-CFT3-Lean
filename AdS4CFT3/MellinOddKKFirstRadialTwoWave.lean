import AdS4CFT3.MellinOddKKPhysicalEvenCollinearExpansion
import AdS4CFT3.MellinOddKKProjectedRadialRecursion
/-!
# The first radial shell needs exactly two collinear transfers

For every even J≥2 the genuine depth-one descendant consists
only of spins J−2 and J. Its two absolute weights are read
from the original Taylor coefficients at n=J−2,J, respectively;
no high-spin angular bank is involved. The q=1 physical Ward
primary is consequently obtained from just these two radial
ancestors at spins J,J+2, independent of the size of J.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialTwoWave
open Finset
open MellinOddKKChargeReadout (block₀ spectrum head₀)
open MellinOddKKPhysicalEvenCollinearExpansion (physical_even)
open MellinOddKKRationalDescendantCollinearExpansion (base weight)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKProjectedRadialRecursion (angular entry)
noncomputable section

theorem two {p:ℚ} (hp:1<p) (i j n:ℕ) (J:1≤j):
    block₀ p i (2*j) 1 n=
      weight p i (2*j) 1 0*kernel (base p i 1) (2*(j-1)) n+
      weight p i (2*j) 1 2*kernel (base p i 1) (2*j) n:=by
  rw [physical_even hp,show min j 1=1 by omega]
  simp only [show 1+1=2 by decide,sum_range_succ,sum_range_zero,zero_add,mul_zero,zero_mul,Nat.add_zero,
    Nat.cast_zero,Nat.mul_zero,Nat.mul_one,show j-1+1=j by omega]

theorem lower {p:ℚ} (hp:1<p) (i j:ℕ) (J:1≤j):
    weight p i (2*j) 1 0=block₀ p i (2*j) 1 (2*(j-1)):=by
  rw [two hp i j _ J];unfold kernel
  rw [ite_eq_left (by omega),ite_eq_right (by omega),show 2*(j-1)-2*(j-1)=0 by omega]
  simp [poch]

theorem upper {p:ℚ} (hp:1<p) (i j:ℕ) (J:1≤j):
    weight p i (2*j) 1 2=block₀ p i (2*j) 1 (2*j)-
      block₀ p i (2*j) 1 (2*(j-1))*kernel (base p i 1) (2*(j-1)) (2*j):=by
  rw [two hp i j _ J,←lower hp i j J]
  have H:kernel (base p i 1) (2*j) (2*j)=1:=by simp [kernel,poch]
  rw [H];ring

theorem first (p l:ℕ) (hp:1<(p:ℚ)):
    spectrum p 1 l=(angular p 1 l-entry p 1 l 0 l-entry p 1 l 0 (l+1))/head₀ p 1 (2*l):=by
  rw [MellinOddKKProjectedRadialRecursion.physical p 1 l hp]
  simp only [range_one,sum_singleton,Nat.sub_zero,show 1+1=2 by decide,
    sum_range_succ,Nat.add_zero]
  ring

#print axioms first
#print axioms lower
#print axioms upper
end
end AdS4CFT3.MellinOddKKFirstRadialTwoWave
