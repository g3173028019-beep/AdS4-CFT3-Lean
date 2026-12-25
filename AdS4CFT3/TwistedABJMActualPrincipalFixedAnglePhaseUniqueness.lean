import AdS4CFT3.TwistedABJMActualPrincipalFixedAngleRadialMinimizer
/-! # Exact radial uniqueness from the actual strictly monotone phases

At fixed angular differences, any two real Cartan configurations
whose true occupation row and column sums coincide have identical
all-pair real differences. Indeed the difference of their phase
occupations paired with their pair radial difference is strictly
positive on any unequal edge. Summation yields zero by the two
independently identical margins. An agreed reference radial
coordinate removes the remaining common translation. This proof
does not require a uniform Hessian eigenvalue or radial spacing.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N:ℕ}

def actualFixedAngleRadialOccupancy(θ:Fin 4→ℝ)(α:Fin N→Fin N→ℝ)(x:ActualRadialPoint N)(i j:Fin N):ℝ:=
  actualFixedAnglePhaseOccupancy θ (α i j) (actualFixedAngleRadialDifference x i j)

theorem actual_fixed_angle_phase_secant_strict(θ:Fin 4→ℝ)(α:ℝ)
    (S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0))(a b:ℝ):
    0≤(actualFixedAnglePhaseOccupancy θ α a-actualFixedAnglePhaseOccupancy θ α b)*(a-b)∧
    ((actualFixedAnglePhaseOccupancy θ α a-actualFixedAnglePhaseOccupancy θ α b)*(a-b)=0↔a=b):=by
  have M:=actual_fixed_angle_phase_occupancy_strict_mono θ α S
  rcases lt_trichotomy a b with H|H|H
  · have E:=mul_pos_of_neg_of_neg (sub_neg.mpr (M H)) (sub_neg.mpr H)
    exact ⟨E.le,⟨fun Q=>(ne_of_gt E Q).elim,fun Q=>(ne_of_lt H Q).elim⟩⟩
  · subst b
    simp
  · have E:=mul_pos (sub_pos.mpr (M H)) (sub_pos.mpr H)
    exact ⟨E.le,⟨fun Q=>(ne_of_gt E Q).elim,fun Q=>(ne_of_gt H Q).elim⟩⟩

theorem actual_fixed_angle_phase_network_difference_energy(θ:Fin 4→ℝ)(α:Fin N→Fin N→ℝ)
    (x y:ActualRadialPoint N)
    (L:∀i:Fin N,∑j:Fin N,actualFixedAngleRadialOccupancy θ α x i j=∑j:Fin N,actualFixedAngleRadialOccupancy θ α y i j)
    (U:∀j:Fin N,∑i:Fin N,actualFixedAngleRadialOccupancy θ α x i j=∑i:Fin N,actualFixedAngleRadialOccupancy θ α y i j):
    (∑i:Fin N,∑j:Fin N,(actualFixedAngleRadialOccupancy θ α x i j-actualFixedAngleRadialOccupancy θ α y i j)*
      (actualFixedAngleRadialDifference x i j-actualFixedAngleRadialDifference y i j))=0:=by
  let r(i j:Fin N):ℝ:=actualFixedAngleRadialOccupancy θ α x i j-actualFixedAngleRadialOccupancy θ α y i j
  have LR(i:Fin N):∑j:Fin N,r i j=0:=by unfold r;rw [Finset.sum_sub_distrib,L i,sub_self]
  have UR(j:Fin N):∑i:Fin N,r i j=0:=by unfold r;rw [Finset.sum_sub_distrib,U j,sub_self]
  have P(i j:Fin N):actualFixedAngleRadialDifference x i j-actualFixedAngleRadialDifference y i j=
      (x (.inr j)-y (.inr j))-(x (.inl i)-y (.inl i)):=by
    unfold actualFixedAngleRadialDifference
    ring
  have K(i j:Fin N):r i j*(actualFixedAngleRadialDifference x i j-actualFixedAngleRadialDifference y i j)=
      r i j*(x (.inr j)-y (.inr j))-r i j*(x (.inl i)-y (.inl i)):=by rw [P,mul_sub]
  change (∑i:Fin N,∑j:Fin N,r i j*(actualFixedAngleRadialDifference x i j-actualFixedAngleRadialDifference y i j))=0
  simp_rw [K,Finset.sum_sub_distrib]
  change (∑i:Fin N,∑j:Fin N,r i j*(x (.inr j)-y (.inr j)))-
      (∑i:Fin N,∑j:Fin N,r i j*(x (.inl i)-y (.inl i)))=0
  have A: (∑i:Fin N,∑j:Fin N,r i j*(x (.inr j)-y (.inr j)))=0:=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,UR,zero_mul,Finset.sum_const_zero]
  have B: (∑i:Fin N,∑j:Fin N,r i j*(x (.inl i)-y (.inl i)))=0:=by
    simp_rw [←Finset.sum_mul,LR,zero_mul,Finset.sum_const_zero]
  rw [A,B,sub_self]

theorem actual_fixed_angle_phase_network_all_pair_unique(θ:Fin 4→ℝ)(α:Fin N→Fin N→ℝ)
    (S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0))
    (x y:ActualRadialPoint N)
    (L:∀i:Fin N,∑j:Fin N,actualFixedAngleRadialOccupancy θ α x i j=∑j:Fin N,actualFixedAngleRadialOccupancy θ α y i j)
    (U:∀j:Fin N,∑i:Fin N,actualFixedAngleRadialOccupancy θ α x i j=∑i:Fin N,actualFixedAngleRadialOccupancy θ α y i j):
    ∀i j,actualFixedAngleRadialDifference x i j=actualFixedAngleRadialDifference y i j:=by
  let e(i j:Fin N):ℝ:=(actualFixedAngleRadialOccupancy θ α x i j-actualFixedAngleRadialOccupancy θ α y i j)*
      (actualFixedAngleRadialDifference x i j-actualFixedAngleRadialDifference y i j)
  have E:∑i:Fin N,∑j:Fin N,e i j=0:=actual_fixed_angle_phase_network_difference_energy θ α x y L U
  have P(i j:Fin N):0≤e i j:=(actual_fixed_angle_phase_secant_strict θ (α i j) (S i j)
    (actualFixedAngleRadialDifference x i j) (actualFixedAngleRadialDifference y i j)).1
  intro i j
  have B:e i j≤0:=by
    calc
      _≤∑v:Fin N,e i v:=Finset.single_le_sum (fun v _=>P i v) (Finset.mem_univ j)
      _≤∑u:Fin N,∑v:Fin N,e u v:=Finset.single_le_sum
        (fun u _=>sum_nonneg fun v _=>P u v) (Finset.mem_univ i)
      _=0:=E
  exact (actual_fixed_angle_phase_secant_strict θ (α i j) (S i j)
    (actualFixedAngleRadialDifference x i j) (actualFixedAngleRadialDifference y i j)).2.mp
    (le_antisymm B (P i j))

theorem actual_fixed_angle_phase_network_radial_unique(θ:Fin 4→ℝ)(α:Fin N→Fin N→ℝ)(i0:Fin N)
    (S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0))
    (x y:ActualRadialPoint N)(A:x (.inl i0)=y (.inl i0))
    (L:∀i:Fin N,∑j:Fin N,actualFixedAngleRadialOccupancy θ α x i j=∑j:Fin N,actualFixedAngleRadialOccupancy θ α y i j)
    (U:∀j:Fin N,∑i:Fin N,actualFixedAngleRadialOccupancy θ α x i j=∑i:Fin N,actualFixedAngleRadialOccupancy θ α y i j):
    x=y:=by
  have E:=actual_fixed_angle_phase_network_all_pair_unique θ α S x y L U
  have V(j:Fin N):x (.inr j)=y (.inr j):=by
    have Q:=E i0 j
    unfold actualFixedAngleRadialDifference at Q
    linarith
  funext u
  cases u with
  | inr j=>exact V j
  | inl i=>
    have Q:=E i i0
    unfold actualFixedAngleRadialDifference at Q
    linarith [V i0]

#print axioms actual_fixed_angle_phase_network_all_pair_unique
#print axioms actual_fixed_angle_phase_network_radial_unique
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
