import AdS4CFT3.M2DunklFiniteTwoMomentumOrdering
import AdS4CFT3.M2DunklFiniteCubicCommutator
/-! # Arbitrary degree of the nonlinear cubic protected-current hierarchy
For the cubic momentum and a pure trace p_d, the difference from
3d times the true Weyl-averaged two-momentum row is multiplication
on the *entire* polynomial spherical state space. Thus computing its
value on 1 really suffices; no presumed faithfulness of a particular
vacuum or large-N approximation is involved. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def cubicEdges (c:ℂ)(n:ℕ)(P:Wave N):Wave N:=
  placed c 0 0 n P+placed c 0 n 0 P+placed c n 0 0 P

theorem edges_kinetic (c:ℂ)(n:ℕ)(P:Wave N)(s:P.IsSymmetric):
    cubicEdges c n P=cubicEdges c n (1:Wave N)*P+3*kineticDrift c (colorPower N n) P:=by
  have a:=placed_reverse c 0 0 n n (by omega) P s
  have b:=placed_reverse c 0 n 0 n (by omega) P s
  have eq:(2:Wave N)*(cubicEdges c n P-(cubicEdges c n (1:Wave N)*P+
    3*kineticDrift c (colorPower N n) P))=0:=by unfold cubicEdges;linear_combination 2*a+b
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by norm_num))

theorem arbitrary_position_contact (c:ℂ)(i:Fin N)(n:ℕ):
    bracket (D c i) (tracePosition N (n+1))=((n+1:ℕ):ℂ) • (coordinate i)^n:=by
  apply LinearMap.ext;intro P
  change D c i (powerSum N (n+1)*P)-powerSum N (n+1)*D c i P=
    ((n+1:ℕ):ℂ) • (((coordinate i)^n) P)
  rw [invariant_multiplier c i _ P (powers_are_invariant _),power_gradient,add_sub_cancel_right,
    position_power,scalar_as_constant];ring

theorem cube_inserts_once {A:Type*}[Ring A](q z:A):
    bracket (q^3) z=q^2*bracket q z+q*bracket q z*q+bracket q z*q^2:=by
  unfold bracket;noncomm_ring

theorem all_three_edges (c:ℂ)(n:ℕ)(P:Wave N):
    bracket (traceMomentum N c 3) (tracePosition N (n+1)) P=
      C ((n+1:ℕ):ℂ)*cubicEdges c n P:=by
  have loc(i:Fin N):bracket ((D c i)^3) (tracePosition N (n+1)) P=
      C ((n+1:ℕ):ℂ)*(D c i (D c i ((X i)^n*P))+
      D c i ((X i)^n*D c i P)+(X i)^n*D c i (D c i P)):=by
    rw [cube_inserts_once,arbitrary_position_contact]
    simp only [mul_smul_comm,smul_mul_assoc,←smul_add,LinearMap.smul_apply,LinearMap.add_apply,
      Module.End.mul_apply,position_power,scalar_as_constant,pow_two]
  rw [traceMomentum,bracket_sum_left,LinearMap.sum_apply]
  simp only [loc,←Finset.mul_sum,Finset.sum_add_distrib,cubicEdges,placed,orderedSecond,colorPower,
    pow_zero,one_mul]

def hierarchyResidual (c:ℂ)(n:ℕ)(P:Wave N):Wave N:=
  bracket (traceMomentum N c 3) (tracePosition N (n+1)) P-
    3*C ((n+1:ℕ):ℂ)*trueTwoMomentum c n P

theorem full_hierarchy_is_multiplication (c:ℂ)(n:ℕ)(P:Wave N)(sym:P.IsSymmetric):
    hierarchyResidual c n P=hierarchyResidual c n (1:Wave N)*P:=by
  simp only [hierarchyResidual,all_three_edges]
  rw [edges_kinetic c n P sym,normalized_weyl_order c n P sym];ring

theorem sharp_scalar_criterion (c:ℂ)(n:ℕ)(F:Wave N):
    (∀P:Wave N,P.IsSymmetric→hierarchyResidual c n P=F*P) ↔ hierarchyResidual c n (1:Wave N)=F:=by
  constructor
  · intro h;simpa using h 1 MvPolynomial.IsSymmetric.one
  · intro h P s;rw [full_hierarchy_is_multiplication c n P s,h]

#print axioms full_hierarchy_is_multiplication
#print axioms sharp_scalar_criterion
end AdS4CFT3.M2DunklFinite
