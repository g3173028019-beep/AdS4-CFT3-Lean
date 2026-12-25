import AdS4CFT3.TwistedABJMActualPrincipalFixedAngleRadialMinimizer
/-! # Directional derivative of the true radial phase network

The exact original phase primitive derivative is composed with every actual radial pair difference and finite sum, plus the reference radial gauge square.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter
variable {N:ℕ}

def actualFixedAngleRadialDirectionLine(x d:ActualRadialPoint N)(t:ℝ):ActualRadialPoint N:=
  fun u=>x u+t*d u

def actualFixedAngleRadialResidualEdge(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)(x:ActualRadialPoint N)(i j:Fin N):ℝ:=
  actualFixedAnglePhaseOccupancy θ (α i j) (actualFixedAngleRadialDifference x i j)-q i j

attribute [local irreducible] actualFixedAngleRadialPrimitive actualFixedAnglePhaseOccupancy

theorem actual_fixed_angle_radial_line_difference_deriv(x d:ActualRadialPoint N)(i j:Fin N):
    HasDerivAt (fun t:ℝ=>actualFixedAngleRadialDifference (actualFixedAngleRadialDirectionLine x d t) i j)
      (actualFixedAngleRadialDifference d i j) 0:=by
  have E:HasDerivAt (fun t:ℝ=>actualFixedAngleRadialDifference x i j+t*actualFixedAngleRadialDifference d i j)
      (actualFixedAngleRadialDifference d i j) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (actualFixedAngleRadialDifference d i j)).const_add
      (actualFixedAngleRadialDifference x i j)
  convert E using 1
  funext t
  unfold actualFixedAngleRadialDifference actualFixedAngleRadialDirectionLine
  ring

theorem actual_phase_radial_chain_rule (F g:ℝ→ℝ)(a b:ℝ)
    (A:HasDerivAt F a (g 0))(B:HasDerivAt g b 0):HasDerivAt (fun t=>F (g t)) (a*b) 0:=
  A.comp 0 B

set_option maxHeartbeats 600000 in
theorem actual_fixed_angle_network_energy_direction_deriv(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)(i0:Fin N)
    (S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0))
    (x d:ActualRadialPoint N):
    HasDerivAt (fun t:ℝ=>actualFixedAngleRadialNetworkEnergy θ α q i0 (actualFixedAngleRadialDirectionLine x d t))
      ((∑i:Fin N,∑j:Fin N,actualFixedAngleRadialResidualEdge θ α q x i j*
        actualFixedAngleRadialDifference d i j)+2*x (.inl i0)*d (.inl i0)) 0:=by
  have E(i j:Fin N):HasDerivAt
      (fun t:ℝ=>actualFixedAngleRadialPrimitive θ (α i j) (q i j)
        (actualFixedAngleRadialDifference (actualFixedAngleRadialDirectionLine x d t) i j))
      (actualFixedAngleRadialResidualEdge θ α q x i j*actualFixedAngleRadialDifference d i j) 0:=by
    let g(t:ℝ):ℝ:=actualFixedAngleRadialDifference (actualFixedAngleRadialDirectionLine x d t) i j
    let F:=actualFixedAngleRadialPrimitive θ (α i j) (q i j)
    have C:g 0=actualFixedAngleRadialDifference x i j:=by simp [g,actualFixedAngleRadialDirectionLine,actualFixedAngleRadialDifference]
    have A:HasDerivAt F (actualFixedAngleRadialResidualEdge θ α q x i j) (g 0):=by
      rw [C]
      exact actual_fixed_angle_radial_primitive_deriv θ (α i j) (q i j) (S i j) _
    have B:HasDerivAt g (actualFixedAngleRadialDifference d i j) 0:=
      actual_fixed_angle_radial_line_difference_deriv x d i j
    exact actual_phase_radial_chain_rule F g _ _ A B
  have Sum:HasDerivAt
      (fun t:ℝ=>∑i:Fin N,∑j:Fin N,actualFixedAngleRadialPrimitive θ (α i j) (q i j)
        (actualFixedAngleRadialDifference (actualFixedAngleRadialDirectionLine x d t) i j))
      (∑i:Fin N,∑j:Fin N,actualFixedAngleRadialResidualEdge θ α q x i j*actualFixedAngleRadialDifference d i j) 0:=
    HasDerivAt.fun_sum (fun i _=>HasDerivAt.fun_sum (fun j _=>E i j))
  have A:HasDerivAt (fun t:ℝ=>x (.inl i0)+t*d (.inl i0)) (d (.inl i0)) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (d (.inl i0))).const_add (x (.inl i0))
  have B:HasDerivAt (fun t:ℝ=>(actualFixedAngleRadialDirectionLine x d t (.inl i0))^2)
      (2*x (.inl i0)*d (.inl i0)) 0:=by
    simpa [actualFixedAngleRadialDirectionLine] using A.fun_pow 2
  exact Sum.fun_add B


#print axioms actual_fixed_angle_network_energy_direction_deriv
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
