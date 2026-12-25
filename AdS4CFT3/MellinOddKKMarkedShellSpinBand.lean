import AdS4CFT3.MellinOddKKRationalPhysicalProjection
import AdS4CFT3.MellinOddKKClosedCollinearProjection
/-!
# The angular projector separately bounds every marked radial shell

For the true r-th radial summand M=J−2r, the marked Taylor
polynomial is a combination only of standard collinear waves
with spins M−2D,...,M, where D=d−r. Thus the upper support bound
is sharper than the full descendant's J. In particular a target
spin L discards every radial shell with 2r>J−L. This is derived
from the original shell's polynomial basis before joining other
radial contributions.
-/
namespace AdS4CFT3.MellinOddKKMarkedShellSpinBand
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch prune)
open MellinOddKKPhysicalWardSpinBand (projected)
open MellinOddKKDescendantTaylorPolynomial (marked eval_fin)
open MellinOddKKMarkedCollinearPolynomial (envelope)
open MellinOddKKCollinearRationalBasis (coefficient spans)
open MellinOddKKCollinearBasisEnvelope (physical_basis)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKClosedCollinearProjection (project one linear finite_sum)
noncomputable section

def weight (A T z:ℚ) (M D k:ℕ):ℚ:=
  let s:=M-2*D;let e:=M-s
  coefficient (2*(A+s)) e (marked A T z s M M D) k*
    (poch A (s+k)^2/poch (2*A) (2*(s+k)))

theorem expansion {A:ℚ} (hA:0<A) (T z:ℚ) (M D n:ℕ):
    projected M D n z T A=
      ∑k∈range (M-(M-2*D)+1),weight A T z M D k*kernel A (M-2*D+k) n:=by
  let s:=M-2*D;let e:=M-s
  change projected M D n z T A=∑k∈range (e+1),weight A T z M D k*kernel A (s+k) n
  have S:s≤M:=by unfold s;omega
  by_cases H:s≤n
  · rw [MellinOddKKDescendantTaylorPolynomial.polynomial hA T z s M M D n (by rfl) (by omega) H]
    have P:=spans (B:=2*(A+s)) (by positivity) e (marked A T z s M M D)
      (MellinOddKKDescendantTaylorPolynomial.degree A T z s M M D (by rfl) (by omega))
    conv_lhs=>rw [P]
    simp only [eval_fin,eval_mul,eval_C,mul_sum]
    apply sum_congr rfl;intro k hk
    have K:k≤e:=by have:=mem_range.mp hk;omega
    rw [mul_left_comm (envelope A s M n),
      physical_basis hA (s:=s) (J:=M) (k:=k) (n:=n) K S H]
    unfold weight
    ring
  · unfold projected
    rw [sum_eq_zero (fun j hj=>ite_eq_left (by
      have:=mem_range.mp hj
      unfold s at H;omega))]
    symm;apply sum_eq_zero;intro k hk
    unfold kernel
    rw [ite_eq_right (by omega),mul_zero]

theorem projected_high {A:ℚ} (hA:1/2<A) (T z:ℚ) (M D L:ℕ) (h:M<L):
    project A (fun n=>projected M D n z T A) L=0:=by
  have E:(fun n=>projected M D n z T A)=fun n=>∑k∈range (M-(M-2*D)+1),
    weight A T z M D k*kernel A (M-2*D+k) n:=funext (expansion (by linarith) T z M D)
  rw [E,finite_sum]
  apply sum_eq_zero;intro k hk
  rw [linear,one hA,if_neg, mul_zero]
  have K:=mem_range.mp hk;omega

theorem projected_low {A:ℚ} (hA:1/2<A) (T z:ℚ) (M D L:ℕ) (h:L<M-2*D):
    project A (fun n=>projected M D n z T A) L=0:=by
  unfold project
  apply sum_eq_zero
  intro n hn
  have N:n≤L:=by have:=mem_range.mp hn;omega
  dsimp only
  unfold projected
  rw [sum_eq_zero (fun j hj=>ite_eq_left (by have:=mem_range.mp hj;omega)),mul_zero]

#print axioms projected_high
#print axioms projected_low
end
end AdS4CFT3.MellinOddKKMarkedShellSpinBand
