import AdS4CFT3.TwistedABJMActualPrincipalFixedAnglePhaseStationarity
import AdS4CFT3.TwistedABJMActualPrincipalFixedAnglePhaseUniqueness
import AdS4CFT3.TwistedABJMActualPrincipalAdditiveCLM
/-! # Necessary and sufficient capacity criterion for actual phase rows

For an allowed fixed angular log profile φ and a prescribed true
integer label vector n, the original imaginary Bethe residual
vanishes exactly iff its lower and upper phase targets can be
realized as the margins of a strictly interior capacity matrix
q_ij∈(0,1). Necessity is the actual phase occupancy of any solution.
Sufficiency is the coercive actual radial phase minimizer, not a
new postulate. The solution's real radial coordinates are unique
up to common translation, and the anchor gauge makes them unique.

This removes the imaginary residual completely for any genuinely
feasible angular/label data. It does not yet solve the independent
real CS rows, which remain the full physical existence bottleneck.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}
abbrev ActualAngularPoint(N:ℕ):=CoeffIndex N→ℝ

def actualFixedAngularPairDifference(φ:ActualAngularPoint N)(i j:Fin N):ℝ:=
  φ (.inr j)-φ (.inl i)

def actualFixedAngularCartanLogPoint(x:ActualRadialPoint N)(φ:ActualAngularPoint N):CoeffPoint N:=
  fun u=>actualFixedAngleLogPoint (φ u) (x u)

def actualPhysicalPhaseTarget(k:ℕ)(η:ℂ)(φ:ActualAngularPoint N)(n:CoeffIndex N→ℤ)(u:CoeffIndex N):ℝ:=
  match u with
  | .inl i=> (k:ℝ)*φ (.inl i)/(2*Real.pi)-(n (.inl i):ℝ)
  | .inr j=> ((k:ℝ)*φ (.inr j)+η.im)/(2*Real.pi)-(n (.inr j):ℝ)

def actualPhysicalStrictPhaseCapacity(k:ℕ)(η:ℂ)(φ:ActualAngularPoint N)(n:CoeffIndex N→ℤ)
    (q:Fin N→Fin N→ℝ):Prop:=
  (∀i j,0<q i j∧q i j<1)∧
  (∀i:Fin N,∑j:Fin N,q i j=actualPhysicalPhaseTarget k η φ n (.inl i))∧
  (∀j:Fin N,∑i:Fin N,q i j=actualPhysicalPhaseTarget k η φ n (.inr j))

def actualPhysicalFixedAngularStrip(θ:Fin 4→ℝ)(φ:ActualAngularPoint N):Prop:=
  ∀i j,actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint (actualFixedAngularPairDifference φ i j) 0)

theorem actual_fixed_angular_log_pair(x:ActualRadialPoint N)(φ:ActualAngularPoint N)(i j:Fin N):
    actualPrincipalPairDifference (actualFixedAngularCartanLogPoint x φ) i j=
      actualFixedAngleLogPoint (actualFixedAngularPairDifference φ i j) (actualFixedAngleRadialDifference x i j):=by
  unfold actualPrincipalPairDifference actualFixedAngularCartanLogPoint actualFixedAngleLogPoint
    actualFixedAngularPairDifference actualFixedAngleRadialDifference
  push_cast
  ring

theorem actual_fixed_angular_cartan_in_strip(θ:Fin 4→ℝ)(φ:ActualAngularPoint N)(x:ActualRadialPoint N)
    (S:actualPhysicalFixedAngularStrip θ φ):
    actualPrincipalCartanStrip θ (actualFixedAngularCartanLogPoint x φ):=by
  intro i j
  rw [actual_fixed_angular_log_pair]
  exact actual_fixed_angle_strip θ _ (S i j) _

theorem actual_fixed_angular_log_phase_edge(θ:Fin 4→ℝ)(φ:ActualAngularPoint N)(x:ActualRadialPoint N)(i j:Fin N):
    (actualPrincipalCartanLogEdges θ (actualFixedAngularCartanLogPoint x φ) i j).im=
      -(2*Real.pi)*actualFixedAngleRadialOccupancy θ (actualFixedAngularPairDifference φ) x i j:=by
  unfold actualPrincipalCartanLogEdges actualFixedAngleRadialOccupancy actualFixedAnglePhaseOccupancy
  rw [actual_fixed_angular_log_pair]
  field_simp [Real.pi_ne_zero] <;>ring

theorem actual_fixed_angular_lower_residual_im(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(φ:ActualAngularPoint N)
    (n:CoeffIndex N→ℤ)(x:ActualRadialPoint N)(i:Fin N):
    (actualPrincipalAdditiveResidual k η θ n (actualFixedAngularCartanLogPoint x φ) (.inl i)).im=
      2*Real.pi*(actualPhysicalPhaseTarget k η φ n (.inl i)-
        ∑j:Fin N,actualFixedAngleRadialOccupancy θ (actualFixedAngularPairDifference φ) x i j):=by
  let w:=actualFixedAngularCartanLogPoint x φ
  change ((k:ℂ)*w (.inl i)+∑j:Fin N,actualPrincipalCartanLogEdges θ w i j-
    (n (.inl i):ℂ)*(2*(Real.pi:ℂ)*I)).im=_
  simp only [Complex.add_im,Complex.sub_im,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one]
  norm_num
  have A:(w (.inl i)).im=φ (.inl i):=by simp [w,actualFixedAngularCartanLogPoint,actualFixedAngleLogPoint,Complex.add_im,Complex.mul_im]
  rw [A]
  have E(j:Fin N): (actualPrincipalCartanLogEdges θ w i j).im=
      -(2*Real.pi)*actualFixedAngleRadialOccupancy θ (actualFixedAngularPairDifference φ) x i j:=
    actual_fixed_angular_log_phase_edge θ φ x i j
  simp_rw [E,←Finset.mul_sum]
  unfold actualPhysicalPhaseTarget
  field_simp [Real.pi_ne_zero] <;>ring

theorem actual_fixed_angular_upper_residual_im(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(φ:ActualAngularPoint N)
    (n:CoeffIndex N→ℤ)(x:ActualRadialPoint N)(j:Fin N):
    (actualPrincipalAdditiveResidual k η θ n (actualFixedAngularCartanLogPoint x φ) (.inr j)).im=
      2*Real.pi*(actualPhysicalPhaseTarget k η φ n (.inr j)-
        ∑i:Fin N,actualFixedAngleRadialOccupancy θ (actualFixedAngularPairDifference φ) x i j):=by
  let w:=actualFixedAngularCartanLogPoint x φ
  change (η+((k:ℂ)*w (.inr j)+∑i:Fin N,actualPrincipalCartanLogEdges θ w i j)-
    (n (.inr j):ℂ)*(2*(Real.pi:ℂ)*I)).im=_
  simp only [Complex.add_im,Complex.sub_im,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one]
  norm_num
  have A:(w (.inr j)).im=φ (.inr j):=by simp [w,actualFixedAngularCartanLogPoint,actualFixedAngleLogPoint,Complex.add_im,Complex.mul_im]
  rw [A]
  have E(i:Fin N): (actualPrincipalCartanLogEdges θ w i j).im=
      -(2*Real.pi)*actualFixedAngleRadialOccupancy θ (actualFixedAngularPairDifference φ) x i j:=
    actual_fixed_angular_log_phase_edge θ φ x i j
  simp_rw [E,←Finset.mul_sum]
  unfold actualPhysicalPhaseTarget
  field_simp [Real.pi_ne_zero] <;>ring

def actualPhysicalPhaseBalanced(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(φ:ActualAngularPoint N)(n:CoeffIndex N→ℤ)
    (x:ActualRadialPoint N):Prop:=
  ∀u,(actualPrincipalAdditiveResidual k η θ n (actualFixedAngularCartanLogPoint x φ) u).im=0

theorem actual_fixed_angular_phase_balance_iff_margins(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(φ:ActualAngularPoint N)
    (n:CoeffIndex N→ℤ)(x:ActualRadialPoint N):
    actualPhysicalPhaseBalanced k η θ φ n x↔
    (∀i:Fin N,∑j:Fin N,actualFixedAngleRadialOccupancy θ (actualFixedAngularPairDifference φ) x i j=
      actualPhysicalPhaseTarget k η φ n (.inl i))∧
    (∀j:Fin N,∑i:Fin N,actualFixedAngleRadialOccupancy θ (actualFixedAngularPairDifference φ) x i j=
      actualPhysicalPhaseTarget k η φ n (.inr j)):=by
  have p:0<2*Real.pi:=by positivity
  constructor
  · intro H
    constructor
    · intro i
      have E:=H (.inl i)
      rw [actual_fixed_angular_lower_residual_im] at E
      exact (sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left p.ne')).symm
    · intro j
      have E:=H (.inr j)
      rw [actual_fixed_angular_upper_residual_im] at E
      exact (sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left p.ne')).symm
  · rintro ⟨L,U⟩ u
    cases u with
    | inl i=>rw [actual_fixed_angular_lower_residual_im,L i,sub_self,mul_zero]
    | inr j=>rw [actual_fixed_angular_upper_residual_im,U j,sub_self,mul_zero]

theorem actual_strict_finite_capacity_has_margin(q:Fin N→Fin N→ℝ)(i0:Fin N)(Q:∀i j,0<q i j∧q i j<1):
    ∃ε:ℝ,0<ε∧∀i j,ε≤q i j∧ε≤1-q i j:=by
  let f(p:Fin N×Fin N):ℝ:=min (q p.1 p.2) (1-q p.1 p.2)
  let T:Finset ℝ:=Finset.univ.image f
  have NE:T.Nonempty:=⟨f (i0,i0),Finset.mem_image.mpr ⟨(i0,i0),Finset.mem_univ _,rfl⟩⟩
  let ε:=T.min' NE
  have E:ε∈T:=T.min'_mem NE
  obtain ⟨p,_,P⟩:=Finset.mem_image.mp E
  have H:0<f p:=lt_min (Q p.1 p.2).1 (sub_pos.mpr (Q p.1 p.2).2)
  refine ⟨ε,by rwa [P] at H,fun i j=>?_⟩
  have A:ε≤f (i,j):=T.min'_le _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
  exact ⟨A.trans (min_le_left _ _),A.trans (min_le_right _ _)⟩

theorem actual_physical_phase_capacity_iff_exact_radial_solution(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (φ:ActualAngularPoint N)(n:CoeffIndex N→ℤ)(i0:Fin N)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPhysicalFixedAngularStrip θ φ):
    (∃q:Fin N→Fin N→ℝ,actualPhysicalStrictPhaseCapacity k η φ n q)↔
      ∃x:ActualRadialPoint N,x (.inl i0)=0∧actualPhysicalPhaseBalanced k η θ φ n x:=by
  constructor
  · rintro ⟨q,Q⟩
    obtain ⟨ε,ε0,A⟩:=actual_strict_finite_capacity_has_margin q i0 Q.1
    obtain ⟨x,X,L,U⟩:=actual_fixed_angle_radial_occupancy_solve θ (actualFixedAngularPairDifference φ) q i0 Bal S ε0 A
    refine ⟨x,X,(actual_fixed_angular_phase_balance_iff_margins k η θ φ n x).mpr ⟨fun i=>?_,fun j=>?_⟩⟩
    · exact (L i).trans (Q.2.1 i)
    · exact (U j).trans (Q.2.2 j)
  · rintro ⟨x,X,H⟩
    let q:=actualFixedAngleRadialOccupancy θ (actualFixedAngularPairDifference φ) x
    obtain ⟨L,U⟩:=(actual_fixed_angular_phase_balance_iff_margins k η θ φ n x).mp H
    exact ⟨q,fun i j=>actual_fixed_angle_phase_occupancy_range θ _ Bal (S i j) _,L,U⟩

theorem actual_physical_phase_balanced_radial_unique(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (φ:ActualAngularPoint N)(n:CoeffIndex N→ℤ)(i0:Fin N)
    (S:actualPhysicalFixedAngularStrip θ φ)(x y:ActualRadialPoint N)(A:x (.inl i0)=y (.inl i0))
    (X:actualPhysicalPhaseBalanced k η θ φ n x)(Y:actualPhysicalPhaseBalanced k η θ φ n y):x=y:=by
  obtain ⟨LX,UX⟩:=(actual_fixed_angular_phase_balance_iff_margins k η θ φ n x).mp X
  obtain ⟨LY,UY⟩:=(actual_fixed_angular_phase_balance_iff_margins k η θ φ n y).mp Y
  exact actual_fixed_angle_phase_network_radial_unique θ (actualFixedAngularPairDifference φ) i0 S x y A
    (fun i=>(LX i).trans (LY i).symm) (fun j=>(UX j).trans (UY j).symm)

#print axioms actual_physical_phase_capacity_iff_exact_radial_solution
#print axioms actual_physical_phase_balanced_radial_unique
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
