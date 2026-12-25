import AdS4CFT3.M2DunklFinitePowerTraceDrift
import AdS4CFT3.M2DunklFiniteHierarchyMultiplier
/-! # A derivative-free exact all-degree cubic scalar on symmetric states
Every surviving coefficient is an ordinary power trace (or a finite
product of at most three traces). The formula includes all interaction
and self terms. This module does not assume the final cancellation
of the three-trace terms or the conjectured identification of states. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

def scalarPlacement (N:ℕ)(c:ℂ)(a b:ℕ):ℕ→Wave N
  | 0=>0
  | k+1=>C ((1+c)*((k+1:ℕ):ℂ))*driftTrace N c a (b+k)-
    C c*(∑t∈range (k+1),(powerSum N t*driftTrace N c a (b+(k-t))+
      (t:Wave N)*powerSum N (a+b+k-1)))

theorem left_spectator (c:ℂ)(i:Fin N)(b k:ℕ):
    (X i)^b*D c i ((X i)^(k+1))=
      C ((1+c)*((k+1:ℕ):ℂ))*(X i)^(b+k)-
      C c*∑t∈range (k+1),powerSum N t*(X i)^(b+(k-t)):=by
  rw [label_power_trace_split,mul_sub]
  congr 1
  · rw [pow_add];ring
  · simp only [Finset.mul_sum,pow_add];apply Finset.sum_congr rfl;intro t _;ring

theorem actual_scalar_placement (c:ℂ)(a b k:ℕ):
    placed c a b k (1:Wave N)=scalarPlacement N c a b k:=by
  cases k with
  | zero=>simp [placed,orderedSecond,colorPower,no_constant_gradient,scalarPlacement]
  | succ k=>
    have row(i:Fin N):(X i)^a*D c i ((X i)^b*D c i ((X i)^(k+1)))=
        C ((1+c)*((k+1:ℕ):ℂ))*((X i)^a*D c i ((X i)^(b+k)))-
        C c*(∑t∈range (k+1),(X i)^a*D c i (powerSum N t*(X i)^(b+(k-t)))):=by
      have move:(X i)^a*(∑t∈range (k+1),D c i (powerSum N t*(X i)^(b+(k-t))))=
          ∑t∈range (k+1),(X i)^a*D c i (powerSum N t*(X i)^(b+(k-t))):=by rw [Finset.mul_sum]
      rw [left_spectator,map_sub,polynomial_scalar_moves,polynomial_scalar_moves,map_sum,←move];ring
    have swap:(∑i:Fin N,∑t∈range (k+1),(X i)^a*D c i (powerSum N t*(X i)^(b+(k-t))))=
        ∑t∈range (k+1),(powerSum N t*driftTrace N c a (b+(k-t))+
          (t:Wave N)*powerSum N (a+b+k-1)):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro t h
      rw [spectator_trace_drift,show a+(b+(k-t))+t-1=a+b+k-1 by have e:=mem_range.mp h;omega]
    simp only [placed,orderedSecond,colorPower,mul_one]
    rw [Finset.sum_congr rfl (fun i _=>row i),Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
      traced_labeled_drift,swap];rfl

def normalizedPlacementScalar (N:ℕ)(c:ℂ)(n:ℕ):Wave N:=
  C (Fintype.card (Places n):ℂ)⁻¹*∑p:Places n,scalarPlacement N c (front p) (middle p) (back p)

theorem exact_nonlinear_multiplier (c:ℂ)(n:ℕ)(P:Wave N)(sym:P.IsSymmetric):
    hierarchyResidual c n P=
      (C ((n+1:ℕ):ℂ)*scalarPlacement N c 0 0 n-
        3*C ((n+1:ℕ):ℂ)*normalizedPlacementScalar N c n)*P:=by
  rw [full_hierarchy_is_multiplication c n P sym]
  simp only [hierarchyResidual,all_three_edges,cubicEdges,trueTwoMomentum,sumPlacements,
    actual_scalar_placement,normalizedPlacementScalar,scalarPlacement,add_zero]

#print axioms actual_scalar_placement
#print axioms exact_nonlinear_multiplier
end AdS4CFT3.M2DunklFinite
