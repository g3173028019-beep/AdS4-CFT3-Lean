import AdS4CFT3.MellinOddKKDescendantTaylorPolynomial
import AdS4CFT3.MellinOddKKCollinearBasisEnvelope
/-!
# Genuine finite standard-collinear expansion of arbitrary AdS₄ descendants

At integral physical charge p, the original Mack/Barnes descendant
at radial depth d and spin J is a linear combination of at most
2d+1 standard collinear hypergeometric columns, with effective base
A'=p/2+2+i+d and spins max(0,J−2d),...,J. The weights are *explicit*
finite rational polynomial coefficients constructed from the four-leg
source, not a hypothesis that a particular conformal-block ansatz
works. Equality holds for every Taylor order n, including all absent
orders below the first physical spin.
-/
namespace AdS4CFT3.MellinOddKKCompleteDescendantCollinearExpansion
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKIntegerReplay (block block_exact)
open MellinOddKKPhysicalWardSpinBand (absent)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKDescendantTaylorPolynomial (column cap)
open MellinOddKKMarkedCollinearPolynomial (envelope)
open MellinOddKKCollinearRationalBasis (coefficient wave spans)
open MellinOddKKCollinearBasisEnvelope (physical_basis)
noncomputable section

def base (p i d:ℕ):ℚ:=((p+4+2*i:ℕ):ℚ)/2+d
def low (J d:ℕ):ℕ:=J-2*d

def weight (p i J d k:ℕ):ℚ:=
  let A:=base p i d;let s:=low J d;let D:=J-s
  coefficient (2*(A+s)) D (column p i J d) k*
    (poch A (s+k)^2/poch (2*A) (2*(s+k)))

theorem physical (p i J d n:ℕ):
    block p i J d n=∑k∈range (J-low J d+1),
      weight p i J d k*kernel (base p i d) (low J d+k) n:=by
  let A:=base p i d;let s:=low J d;let D:=J-s
  have HA:0<A:=by unfold A base;positivity
  have SJ:s≤J:=by unfold s low;omega
  have HD:D≤2*d:=by unfold D s low;omega
  by_cases H:s≤n
  · unfold weight;dsimp only
    have P:=spans (B:=2*(A+s)) (by positivity) D (column p i J d) (cap p i J d)
    rw [MellinOddKKDescendantTaylorPolynomial.full p i J d n H]
    change envelope A s J n*(column p i J d).eval ((n-s:ℕ):ℚ)=_
    conv_lhs=>rw [P]
    simp only [MellinOddKKDescendantTaylorPolynomial.eval_fin,eval_mul,eval_C,mul_sum]
    apply sum_congr rfl;intro k hk
    have K:=mem_range.mp hk
    rw [mul_left_comm (envelope A s J n),
      physical_basis HA (s:=s) (J:=J) (k:=k) (n:=n) (by unfold D at K;omega) SJ H]
    change coefficient (2*(A+s)) D (column p i J d) k*_=_
    ring
  · have G:n+2*d<J:=by unfold s low at H;omega
    rw [block_exact,absent p i J d n G]
    symm;apply sum_eq_zero;intro k hk
    unfold kernel
    rw [ite_eq_right (show ¬low J d+k≤n by unfold s at H;omega),mul_zero]

theorem number_of_waves (J d:ℕ):(range (J-low J d+1)).card≤2*d+1:=by
  rw [card_range];unfold low;omega

/-- The complete original angular Taylor column can therefore be
recovered by the same finite set of purely rational weights at
every Taylor index. There is no angular spin-cutoff approximation. -/
theorem readout (p i J d:ℕ):
    (fun n=>block p i J d n)=
      ∑k∈range (J-low J d+1),weight p i J d k •
        (fun n:ℕ=>kernel (base p i d) (low J d+k) n):=by
  funext n;rw [physical]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

#print axioms physical
#print axioms readout
end
end AdS4CFT3.MellinOddKKCompleteDescendantCollinearExpansion
