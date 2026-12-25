import AdS4CFT3.TwistedABJMActualPairedJacobianBlocks
import AdS4CFT3.TwistedABJMActualSplitPairedOriginalRows
import AdS4CFT3.TwistedABJMActualSplitNaturalActivity
/-!
# The real paired CS block is the actual four-flavor physical Jacobian

The natural aggregate slope has exact anti-conjugate radial
reciprocity, at arbitrary balanced positive split and every strict
allowed angle. Together with the verified physical tangent-edge
identity and exact paired Cartan chart this identifies the entire
original microscopic logarithmic determinant with its real
common/relative block representation.
-/
noncomputable section
open scoped Classical Matrix ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Complex Finset
variable {N k:ℕ}

theorem actual_split_natural_slope_reflection (a b:ℝ) (s:ℂ):
    actualSplitNaturalSlope a b (-conj s)= -conj (actualSplitNaturalSlope a b s):=by
  unfold actualSplitNaturalSlope
  rw [Complex.cosh_neg,Complex.cosh_conj,Complex.sinh_neg,Complex.sinh_conj]
  simp only [map_sub,map_div₀,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
  rw [show -conj (Complex.sinh s)+I*(Real.sin b:ℂ)=
      -(conj (Complex.sinh s)+(-I)*(Real.sin b:ℂ)) by ring,
    show -conj (Complex.sinh s)-I*(Real.sin a:ℂ)=
      -(conj (Complex.sinh s)-(-I)*(Real.sin a:ℂ)) by ring]
  rw [div_neg,div_neg]
  ring

def actualSplitPairedSlope (A B:ℝ) (x δ:ActualPairedRealPoint N) (i j:Fin N):ℂ:=
  actualSplitNaturalSlope A B
    (actualFixedAngleLogPoint (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j))

theorem actual_split_paired_slope_anti (A B:ℝ) (x δ:ActualPairedRealPoint N) (i j:Fin N):
    actualSplitPairedSlope A B x δ j i= -star (actualSplitPairedSlope A B x δ i j):=by
  unfold actualSplitPairedSlope
  rw [show actualFixedAngleLogPoint (actualPairedAngleAvg δ j i) (actualPairedRadialDiff x j i)=
      -conj (actualFixedAngleLogPoint (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)) by
      unfold actualFixedAngleLogPoint actualPairedAngleAvg actualPairedRadialDiff
      simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
      push_cast
      ring]
  exact actual_split_natural_slope_reflection A B _

theorem actual_split_paired_slope_dissipates (A B:ℝ) (P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N) (OK:δ∈actualSplitPairedAllowed N A B) (i j:Fin N):
    0< -(actualSplitPairedSlope A B x δ i j).im:=by
  unfold actualSplitPairedSlope
  exact actual_split_natural_slope_strict_dissipation A B P _
    ((actual_split_allowed_angle_strip A B _ _).mpr
      (actual_split_paired_angle_allowed_avg A B δ OK i j))

theorem actual_split_paired_original_J_blocks (k:ℕ) (θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi) (Bal:∑a:Fin 4,θ a=2*Real.pi)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)):
    let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
    let z:=actualExpCartanLogPoint w
    originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)=
      edgeJacobian (k:ℂ) (actualSplitPairedSlope (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ):=by
  dsimp only
  unfold originalLogJacobian
  congr 1
  funext i j
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
  change tangentEdge (actualPhysicalAngleFugacity θ) (Complex.exp (w (.inr j))/Complex.exp (w (.inl i)))=_
  rw [←Complex.exp_sub,show w (.inr j)-w (.inl i)=actualSplitShiftedPair θ w i j+
      I*(actualSplitAngleCenter θ:ℂ) by unfold actualSplitShiftedPair; ring,
    ←actual_split_physical_tangent_edge θ P Bal _ (actual_split_paired_cartan_in_strip k θ x δ OK i j)]
  rw [actual_split_paired_cartan_shifted_pair]
  rfl

theorem actual_split_paired_original_log_det_blocks (k:ℕ) (θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi) (Bal:∑a:Fin 4,θ a=2*Real.pi)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)):
    let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
    let z:=actualExpCartanLogPoint w
    (originalLogJacobian (k:ℂ) (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)).det=
      ((pairedCSRealBlock (k:ℝ) (actualSplitPairedSlope (actualSplitLowerAngle θ)
        (actualSplitUpperAngle θ) x δ)).det:ℂ):=by
  dsimp only
  rw [actual_split_paired_original_J_blocks k θ P Bal x δ OK]
  exact actual_paired_CS_det_real_block _ _ (actual_split_paired_slope_anti _ _ x δ)

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
