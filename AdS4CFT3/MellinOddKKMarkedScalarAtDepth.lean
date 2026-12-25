import AdS4CFT3.MellinOddKKDescendantTaylorPolynomial
/-!
# Exact scalar evaluation of the clipped marked polynomial

The existing polynomial basis expresses the original full physical
descendant after removing a common hypergeometric envelope.
Evaluating it at integer Taylor displacement x requires only a
falling factorial and two rising products. Their orders are at
most J−s≤2d for every allowed mark. This removes all polynomial
evaluation from the numerical descendant readout and is useful
when comparing the higher inward OPE towers analytically.
-/
namespace AdS4CFT3.MellinOddKKMarkedScalarAtDepth
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDescendantTaylorPolynomial (marked eval_fin)
open MellinOddKKMarkedCollinearPolynomial (mark evaluation)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def scalarMark (A:ℚ) (s J M j k x:ℕ):ℚ:=
    (-1:ℚ)^(M-j)*(x.descFactorial (M-j-s):ℚ)*
      poch (A+s+x) (j-k)*poch (2*A+(M-k)+s+x) (J-(M-k))

theorem mark_exact (A:ℚ) (s J M j k x:ℕ):
    (mark A s J M j k).eval (x:ℚ)=scalarMark A s J M j k x:=by
  unfold mark scalarMark
  simp only [eval_mul,eval_C,evaluation,descPochhammer_eval_eq_descFactorial]

def angular (A T z:ℚ) (s J M D x:ℕ):ℚ:=
  ∑j∈range (min M (2*D)+1),∑k∈range (j+1),
     coeff M D j z*(j.choose k:ℚ)*(-1:ℚ)^(j-k)*B T T k 0*
       scalarMark A s J M j k x

theorem angular_exact (A T z:ℚ) (s J M D x:ℕ):
    (marked A T z s J M D).eval (x:ℚ)=angular A T z s J M D x:=by
  unfold marked angular
  simp only [eval_fin,eval_mul,eval_C,mark_exact]

theorem orders {s J M D j k:ℕ} (h:s≤M-2*D) (jD:j≤2*D)
    (jM:j≤M) (kj:k≤j) (MJ:M≤J):
    M-j-s≤J-s ∧ j-k≤J-s ∧ J-(M-k)≤J-s:=by omega

theorem physical_orders (J d r j k:ℕ) (r0:r≤d) (rJ:2*r≤J)
    (jD:j≤2*(d-r)) (jM:j≤J-2*r) (kj:k≤j):
    let s:=J-2*d;let M:=J-2*r
    M-j-s≤2*d ∧ j-k≤2*d ∧ J-(M-k)≤2*d:=by
  have H:=orders (s:=J-2*d) (J:=J) (M:=J-2*r) (D:=d-r)
    (j:=j) (k:=k) (by omega) jD jM kj (by omega)
  omega

#print axioms angular_exact
#print axioms physical_orders
end
end AdS4CFT3.MellinOddKKMarkedScalarAtDepth
