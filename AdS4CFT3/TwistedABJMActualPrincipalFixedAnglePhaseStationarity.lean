import AdS4CFT3.TwistedABJMActualPrincipalFixedAngleRadialDirectionDerivative
/-! # Exact stationary imaginary row equations and radial gauge

The true radial phase-network minimizer satisfies all row and
column occupancies exactly. Common translation removes the
reference square without modifying any pair differences. Direct
directional differentiation of each original phase primitive and
the finite sums then gives the original two node stationarity
equations, with independent coordinate variations. No fictitious
auxiliary interaction or equality of the two radial node arrays
is imposed.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter
variable {N:ℕ}

attribute [local irreducible] actualFixedAngleRadialPrimitive actualFixedAnglePhaseOccupancy

theorem actual_fixed_angle_network_minimizer_anchor_zero(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)(i0:Fin N)
    (x:ActualRadialPoint N)(H:∀y:ActualRadialPoint N,
      actualFixedAngleRadialNetworkEnergy θ α q i0 x≤actualFixedAngleRadialNetworkEnergy θ α q i0 y):
    x (.inl i0)=0:=by
  let y:ActualRadialPoint N:=fun u=>x u-x (.inl i0)
  have D(i j:Fin N):actualFixedAngleRadialDifference y i j=actualFixedAngleRadialDifference x i j:=by
    unfold actualFixedAngleRadialDifference y
    ring
  have E:y (.inl i0)=0:=by simp [y]
  have V:=H y
  unfold actualFixedAngleRadialNetworkEnergy at V
  simp_rw [D,E,zero_pow (by norm_num:2≠0),add_zero] at V
  have Q:(x (.inl i0))^2≤0:=by linarith
  nlinarith [sq_nonneg (x (.inl i0))]

theorem actual_fixed_angle_network_minimizer_direction_zero(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)(i0:Fin N)
    (S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0))
    (x:ActualRadialPoint N)(H:∀y:ActualRadialPoint N,
      actualFixedAngleRadialNetworkEnergy θ α q i0 x≤actualFixedAngleRadialNetworkEnergy θ α q i0 y)
    (d:ActualRadialPoint N):
    (∑i:Fin N,∑j:Fin N,actualFixedAngleRadialResidualEdge θ α q x i j*actualFixedAngleRadialDifference d i j)=0:=by
  let f(t:ℝ):ℝ:=actualFixedAngleRadialNetworkEnergy θ α q i0 (actualFixedAngleRadialDirectionLine x d t)
  have E:actualFixedAngleRadialDirectionLine x d 0=x:=by funext u;simp [actualFixedAngleRadialDirectionLine]
  have L:IsLocalMin f 0:=by
    unfold IsLocalMin
    exact Filter.Eventually.of_forall (fun t=>by unfold f;rw [E];exact H _)
  have D:=L.hasDerivAt_eq_zero (actual_fixed_angle_network_energy_direction_deriv θ α q i0 S x d)
  have A:=actual_fixed_angle_network_minimizer_anchor_zero θ α q i0 x H
  rwa [A,mul_zero,zero_mul,add_zero] at D

theorem actual_fixed_angle_network_minimizer_row_sums(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)(i0:Fin N)
    (S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0))
    (x:ActualRadialPoint N)(H:∀y:ActualRadialPoint N,
      actualFixedAngleRadialNetworkEnergy θ α q i0 x≤actualFixedAngleRadialNetworkEnergy θ α q i0 y):
    (∀i:Fin N,∑j:Fin N,actualFixedAngleRadialResidualEdge θ α q x i j=0)∧
    (∀j:Fin N,∑i:Fin N,actualFixedAngleRadialResidualEdge θ α q x i j=0):=by
  constructor
  · intro i
    let d:ActualRadialPoint N:=fun u=>if u=.inl i then 1 else 0
    have D:=actual_fixed_angle_network_minimizer_direction_zero θ α q i0 S x H d
    have E(a b:Fin N):actualFixedAngleRadialDifference d a b=if a=i then -1 else 0:=by
      unfold actualFixedAngleRadialDifference d
      by_cases A:a=i <;>simp [A]
    simp_rw [E,mul_ite,mul_neg_one,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq'] at D
    simp only [Finset.mem_univ,if_true] at D
    rw [Finset.sum_neg_distrib,neg_eq_zero] at D
    exact D
  · intro j
    let d:ActualRadialPoint N:=fun u=>if u=.inr j then 1 else 0
    have D:=actual_fixed_angle_network_minimizer_direction_zero θ α q i0 S x H d
    have E(a b:Fin N):actualFixedAngleRadialDifference d a b=if b=j then 1 else 0:=by
      unfold actualFixedAngleRadialDifference d
      by_cases B:b=j <;>simp [B]
    simp_rw [E,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq'] at D
    simpa only [Finset.mem_univ,if_true] using D

theorem actual_fixed_angle_radial_occupancy_solve(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)(i0:Fin N)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0))
    {ε:ℝ}(ε0:0<ε)(Q:∀i j,ε≤q i j∧ε≤1-q i j):
    ∃x:ActualRadialPoint N,x (.inl i0)=0∧
      (∀i:Fin N,∑j:Fin N,actualFixedAnglePhaseOccupancy θ (α i j) (actualFixedAngleRadialDifference x i j)=∑j:Fin N,q i j)∧
      (∀j:Fin N,∑i:Fin N,actualFixedAnglePhaseOccupancy θ (α i j) (actualFixedAngleRadialDifference x i j)=∑i:Fin N,q i j):=by
  obtain ⟨x,H⟩:=actual_fixed_angle_radial_network_global_minimizer θ α q i0 Bal S ε0 Q
  obtain ⟨L,U⟩:=actual_fixed_angle_network_minimizer_row_sums θ α q i0 S x H
  refine ⟨x,actual_fixed_angle_network_minimizer_anchor_zero θ α q i0 x H,fun i=>?_,fun j=>?_⟩
  · have E:=L i
    unfold actualFixedAngleRadialResidualEdge at E
    rw [Finset.sum_sub_distrib,sub_eq_zero] at E
    exact E
  · have E:=U j
    unfold actualFixedAngleRadialResidualEdge at E
    rw [Finset.sum_sub_distrib,sub_eq_zero] at E
    exact E

#print axioms actual_fixed_angle_network_minimizer_row_sums
#print axioms actual_fixed_angle_radial_occupancy_solve
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
