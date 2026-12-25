import AdS4CFT3.TwistedABJMActualNaturalAggregateSecant

/-! # Global original Bethe integer-label injectivity on true natural split arc
The actual strict dissipative aggregate secant applied to the original CS
signed work gives global uniqueness for each true unwrapped integer vector. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Finset Filter MeasureTheory Matrix
variable {N k:ℕ}

def actualSplitShiftedPair(θ:Fin 4→ℝ)(w:CoeffPoint N)(i j:Fin N):ℂ:=
  w (.inr j)-w (.inl i)-I*(actualSplitAngleCenter θ:ℂ)

def actualSplitCartanStrip(θ:Fin 4→ℝ)(w:CoeffPoint N):Prop:=
  ∀i j,actualSplitNaturalStrip (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitShiftedPair θ w i j)

def actualSplitCartanEdges(θ:Fin 4→ℝ)(w:CoeffPoint N)(i j:Fin N):ℂ:=
  actualSplitNaturalLogEdge (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitShiftedPair θ w i j)

def actualSplitCartanRows(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N):CoeffPoint N:=
  Sum.elim (actualLowerUnwrappedBetheRow k (lowerTuple w) (actualSplitCartanEdges θ w))
    (actualUpperUnwrappedBetheRow k η (upperTuple w) (actualSplitCartanEdges θ w))

def actualSplitIntegerLabel(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)(n:CoeffIndex N→ℤ):Prop:=
  ∀u,actualSplitCartanRows k η θ w u=(n u:ℂ)*(2*(Real.pi:ℂ)*I)

def actualSplitCartanSecant(θ:Fin 4→ℝ)(u v:CoeffPoint N)(i j:Fin N):ℂ:=
  actualSplitSecantAverage (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
    (actualSplitShiftedPair θ u i j) (actualSplitShiftedPair θ v i j)

theorem actual_split_cartan_finite_secant(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(k:ℕ)(η:ℂ)(u v:CoeffPoint N)
    (U:actualSplitCartanStrip θ u)(V:actualSplitCartanStrip θ v):
    actualSplitCartanRows k η θ v-actualSplitCartanRows k η θ u=
      (edgeJacobian (k:ℂ) (actualSplitCartanSecant θ u v)).mulVec (v-u):=by
  have E(i j:Fin N):actualSplitCartanSecant θ u v i j*
      ((v (.inr j)-u (.inr j))-(v (.inl i)-u (.inl i)))=
      actualSplitCartanEdges θ v i j-actualSplitCartanEdges θ u i j:=by
    rw [show (v (.inr j)-u (.inr j))-(v (.inl i)-u (.inl i))=
      actualSplitShiftedPair θ v i j-actualSplitShiftedPair θ u i j by unfold actualSplitShiftedPair;ring]
    exact (actual_split_secant_exact _ _ (actual_split_centered_parameters θ P Bal).1 (U i j) (V i j)).1.symm
  funext x
  cases x with
  | inl i=>
    rw [actual_generic_edge_lower_action]
    simp only [Pi.sub_apply,actualSplitCartanRows,Sum.elim_inl,actualLowerUnwrappedBetheRow,lowerTuple,E,sum_sub_distrib]
    ring
  | inr j=>
    rw [actual_generic_edge_upper_action]
    simp only [Pi.sub_apply,actualSplitCartanRows,Sum.elim_inr,actualUpperUnwrappedBetheRow,upperTuple,E,sum_sub_distrib]
    ring

theorem actual_split_cartan_rows_injective(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)(η:ℂ):
    Set.InjOn (actualSplitCartanRows (N:=N) k η θ) {w|actualSplitCartanStrip θ w}:=by
  intro u U v V E
  have D:=actual_split_cartan_finite_secant θ P Bal k η u v U V
  rw [E,sub_self] at D
  have J:=actual_strict_edge_action_kernel hk (actualSplitCartanSecant θ u v) (v-u)
    (fun i j=>(actual_split_secant_exact _ _ (actual_split_centered_parameters θ P Bal).1 (U i j) (V i j)).2) D.symm
  exact (sub_eq_zero.mp J).symm

theorem actual_split_cartan_exponential(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(k:ℕ)(η:ℂ)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)(u:CoeffIndex N):
    Complex.exp (actualSplitCartanRows k η θ w u)=
      trueRows k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w) u:=by
  let z:=actualExpCartanLogPoint w
  have E(i j:Fin N):Complex.exp (actualSplitCartanEdges θ w i j)=
    matter (actualPhysicalAngleFugacity θ) (upperTuple z j/lowerTuple z i):=by
    unfold actualSplitCartanEdges
    rw [actual_split_physical_log_exp θ P Bal _ (S i j)]
    congr 1
    change Complex.exp (actualSplitShiftedPair θ w i j+I*(actualSplitAngleCenter θ:ℂ))=
      Complex.exp (w (.inr j))/Complex.exp (w (.inl i))
    rw [←Complex.exp_sub]
    congr 1
    unfold actualSplitShiftedPair
    ring
  cases u with
  | inl i=>
    exact actual_lower_unwrapped_bethe_row_exponential (z:=z) (lowerTuple w)
      (actualSplitCartanEdges θ w) (fun _=>rfl) E i
  | inr j=>
    exact actual_upper_unwrapped_bethe_row_exponential (z:=z) (upperTuple w)
      (actualSplitCartanEdges θ w) (fun _=>rfl) E rfl j

theorem actual_split_cartan_vacuum_iff_labels(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(k:ℕ)(η:ℂ)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w):
    solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))↔
      ∃n,actualSplitIntegerLabel k η θ w n:=by
  constructor
  · intro H
    have E(u:CoeffIndex N):∃m:ℤ,actualSplitCartanRows k η θ w u=(m:ℂ)*(2*(Real.pi:ℂ)*I):=by
      apply Complex.exp_eq_one_iff.mp
      rw [actual_split_cartan_exponential θ P Bal k η w S u,trueRows_at_vacuum H];rfl
    choose n L using E
    exact ⟨n,L⟩
  · rintro ⟨n,L⟩
    have E(u:CoeffIndex N):trueRows k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w) u=1:=by
      rw [←actual_split_cartan_exponential θ P Bal k η w S u]
      exact Complex.exp_eq_one_iff.mpr ⟨n u,L u⟩
    exact ⟨fun i=>E (.inl i),fun j=>E (.inr j)⟩

#print axioms actual_split_cartan_rows_injective
#print axioms actual_split_cartan_vacuum_iff_labels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
