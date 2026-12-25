import AdS4CFT3.TwistedABJMActualPrincipalPhaseOccupancy
import AdS4CFT3.TwistedABJMActualPrincipalBranchInjectivity
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! # A coercive original phase-network radial functional

At fixed actual allowed angle differences and a strictly interior
target capacity matrix q_ij, minimize the sum of genuine microscopic
phase primitives over both real radial node variables. The only
unpenalized degeneracy is common translation. Adding the square of
a reference lower coordinate selects the common radial gauge but
does not change the phase stationarity equations.

The checked scalar bound ε|y_j−x_i|−2 yields a bounded sublevel
in the true finite real Cartan function space; compactness and
continuity give a global minimizer. We use the complete physical
bipartite edges, not a simplified nearest-neighbor network.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Metric
variable {N:ℕ}
abbrev ActualRadialPoint(N:ℕ):=CoeffIndex N→ℝ

def actualFixedAngleRadialDifference(x:ActualRadialPoint N)(i j:Fin N):ℝ:=
  x (.inr j)-x (.inl i)

def actualFixedAngleRadialPairNorm(x:ActualRadialPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,|actualFixedAngleRadialDifference x i j|

def actualFixedAngleRadialNetworkEnergy(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)
    (i0:Fin N)(x:ActualRadialPoint N):ℝ:=
  (∑i:Fin N,∑j:Fin N,actualFixedAngleRadialPrimitive θ (α i j) (q i j)
    (actualFixedAngleRadialDifference x i j))+(x (.inl i0))^2

theorem actual_fixed_angle_network_pair_norm_nonneg(x:ActualRadialPoint N):
    0≤actualFixedAngleRadialPairNorm x:=by
  unfold actualFixedAngleRadialPairNorm
  exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _))

theorem actual_fixed_angle_radial_pair_le_norm(x:ActualRadialPoint N)(i j:Fin N):
    |actualFixedAngleRadialDifference x i j|≤actualFixedAngleRadialPairNorm x:=by
  calc
    _≤∑v:Fin N,|actualFixedAngleRadialDifference x i v|:=
      Finset.single_le_sum (fun v _=>abs_nonneg _) (Finset.mem_univ j)
    _≤_:=by
      unfold actualFixedAngleRadialPairNorm
      exact Finset.single_le_sum (f:=fun u:Fin N=>∑v:Fin N,|actualFixedAngleRadialDifference x u v|)
        (fun u _=>sum_nonneg (fun v _=>abs_nonneg _)) (Finset.mem_univ i)

theorem actual_fixed_angle_radial_anchor_norm(x:ActualRadialPoint N)(i0:Fin N)(u:CoeffIndex N):
    |x u|≤|x (.inl i0)|+2*actualFixedAngleRadialPairNorm x:=by
  let D:=actualFixedAngleRadialPairNorm x
  have D0:0≤D:=actual_fixed_angle_network_pair_norm_nonneg x
  have U(j:Fin N):|x (.inr j)|≤|x (.inl i0)|+D:=by
    have E:=actual_fixed_angle_radial_pair_le_norm x i0 j
    change |x (.inr j)-x (.inl i0)|≤D at E
    have V: x (.inr j)=x (.inl i0)+(x (.inr j)-x (.inl i0)):=by ring
    calc
      |x (.inr j)|=|x (.inl i0)+(x (.inr j)-x (.inl i0))|:=congrArg abs V
      _≤|x (.inl i0)|+|x (.inr j)-x (.inl i0)|:=abs_add_le _ _
      _≤_:=by linarith
  cases u with
  | inr j=>exact (U j).trans (by linarith)
  | inl i=>
    have E:=actual_fixed_angle_radial_pair_le_norm x i i0
    change |x (.inr i0)-x (.inl i)|≤D at E
    have V:x (.inl i)=x (.inr i0)-(x (.inr i0)-x (.inl i)):=by ring
    calc
      |x (.inl i)|=|x (.inr i0)-(x (.inr i0)-x (.inl i))|:=congrArg abs V
      _≤|x (.inr i0)|+|x (.inr i0)-x (.inl i)|:=abs_sub _ _
      _≤_:=by linarith [U i0]

theorem actual_fixed_angle_radial_network_energy_zero(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)(i0:Fin N):
    actualFixedAngleRadialNetworkEnergy θ α q i0 0=0:=by
  simp [actualFixedAngleRadialNetworkEnergy,actualFixedAngleRadialDifference,actualFixedAngleRadialPrimitive]

theorem actual_fixed_angle_radial_network_energy_continuous(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)
    (i0:Fin N)(S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0)):
    Continuous (actualFixedAngleRadialNetworkEnergy θ α q i0):=by
  have C:Continuous (fun x:ActualRadialPoint N=>∑i:Fin N,∑j:Fin N,actualFixedAngleRadialPrimitive θ (α i j) (q i j)
      (actualFixedAngleRadialDifference x i j)):=by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (actual_fixed_angle_radial_primitive_continuous θ _ _ (S i j)).comp
      ((continuous_apply (Sum.inr j:CoeffIndex N)).sub (continuous_apply (Sum.inl i:CoeffIndex N)))
  have A:Continuous (fun x:ActualRadialPoint N=>(x (.inl i0))^2):=by fun_prop
  exact C.add A

theorem actual_fixed_angle_radial_network_energy_coercive(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)
    (i0:Fin N)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0))
    {ε:ℝ}(Q:∀i j,ε≤q i j∧ε≤1-q i j)(x:ActualRadialPoint N):
    ε*actualFixedAngleRadialPairNorm x-2*(N:ℝ)^2+(x (.inl i0))^2≤
      actualFixedAngleRadialNetworkEnergy θ α q i0 x:=by
  have C (i j : Fin N) : ε * |actualFixedAngleRadialDifference x i j| - 2 ≤
      actualFixedAngleRadialPrimitive θ (α i j) (q i j) (actualFixedAngleRadialDifference x i j):=
    actual_fixed_angle_radial_primitive_coercive θ _ _ Bal (S i j) (Q i j).1 (Q i j).2 _
  have E:(∑i:Fin N,∑j:Fin N,(ε * |actualFixedAngleRadialDifference x i j| - 2))≤
      ∑i:Fin N,∑j:Fin N,actualFixedAngleRadialPrimitive θ (α i j) (q i j) (actualFixedAngleRadialDifference x i j):=
    Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>C i j))
  simp_rw [Finset.sum_sub_distrib,←Finset.mul_sum] at E
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at E
  unfold actualFixedAngleRadialNetworkEnergy actualFixedAngleRadialPairNorm
  nlinarith [E]

theorem actual_fixed_angle_radial_network_sublevel_bound(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)
    (i0:Fin N)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0))
    {ε:ℝ}(ε0:0<ε)(Q:∀i j,ε≤q i j∧ε≤1-q i j)(x:ActualRadialPoint N)
    (H:actualFixedAngleRadialNetworkEnergy θ α q i0 x≤0):
    ‖x‖≤2*(N:ℝ)^2+1+4*(N:ℝ)^2/ε:=by
  have E:=(actual_fixed_angle_radial_network_energy_coercive θ α q i0 Bal S Q x).trans H
  have D0:=actual_fixed_angle_network_pair_norm_nonneg x
  have D:actualFixedAngleRadialPairNorm x≤2*(N:ℝ)^2/ε:=by
    apply (le_div_iff₀ ε0).mpr
    nlinarith [sq_nonneg (x (.inl i0))]
  have A:(x (.inl i0))^2≤2*(N:ℝ)^2:=by nlinarith [mul_nonneg ε0.le D0]
  have U:|x (.inl i0)|≤(x (.inl i0))^2+1:=by
    rcases le_total 0 (x (.inl i0)) with L|L
    · rw [abs_of_nonneg L]
      nlinarith [sq_nonneg (x (.inl i0)-1/2)]
    · rw [abs_of_nonpos L]
      nlinarith [sq_nonneg (x (.inl i0)+1/2)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro u
  rw [Real.norm_eq_abs]
  have V:=actual_fixed_angle_radial_anchor_norm x i0 u
  rw [show 4*(N:ℝ)^2/ε=2*(2*(N:ℝ)^2/ε) by ring]
  linarith [V,D,A,U]

theorem actual_fixed_angle_radial_network_global_minimizer(θ:Fin 4→ℝ)(α q:Fin N→Fin N→ℝ)
    (i0:Fin N)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (S:∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (α i j) 0))
    {ε:ℝ}(ε0:0<ε)(Q:∀i j,ε≤q i j∧ε≤1-q i j):
    ∃x:ActualRadialPoint N,∀y:ActualRadialPoint N,
      actualFixedAngleRadialNetworkEnergy θ α q i0 x≤actualFixedAngleRadialNetworkEnergy θ α q i0 y:=by
  let f:=actualFixedAngleRadialNetworkEnergy θ α q i0
  let K:Set (ActualRadialPoint N):={x|f x≤0}
  have C:Continuous f:=actual_fixed_angle_radial_network_energy_continuous θ α q i0 S
  have E:0∈K:=by change f 0≤0;unfold f;rw [actual_fixed_angle_radial_network_energy_zero]
  have closed:IsClosed K:=isClosed_le C continuous_const
  have Sub:K⊆closedBall 0 (2*(N:ℝ)^2+1+4*(N:ℝ)^2/ε):=by
    intro x X
    rw [Metric.mem_closedBall,dist_zero_right]
    exact actual_fixed_angle_radial_network_sublevel_bound θ α q i0 Bal S ε0 Q x X
  have CK:IsCompact K:=(isCompact_closedBall _ _).of_isClosed_subset closed Sub
  obtain ⟨x,X,V⟩:=CK.exists_isMinOn ⟨0,E⟩ C.continuousOn
  refine ⟨x,fun y=>?_⟩
  by_cases Y:y∈K
  · exact V Y
  · have X':f x≤0:=X
    have Y':0<f y:=lt_of_not_ge Y
    exact X'.trans Y'.le

#print axioms actual_fixed_angle_radial_network_sublevel_bound
#print axioms actual_fixed_angle_radial_network_global_minimizer
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
