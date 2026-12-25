import AdS4CFT3.TwistedABJMActualSplitHandleAngularRate
import AdS4CFT3.TwistedABJMActualSplitPhysicalEscapeRadius
/-!
# Direct actual selected handle with only the radial determinant remaining

For every actual physical selected finite root, no matter how
small the angular wall gaps, the absolute error after removing
the true radial Schur log and signed CS/short-pair observable
is at most a chemical-dependent O(N)+the explicit O(N log N)
angular normalization. This is not a bound on the radial
Schur determinant itself nor an assertion of its large-N rate.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Finset
variable {N k:ℕ}

theorem actual_split_physical_Schur_handle_error(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    ∃C:ℝ,0≤C∧∀{N:ℕ}(x δ:ActualPairedRealPoint N)
      (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ))
      (Act:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ)
        (actualExpCartanLogPoint (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ)))
      (RealEq:∀i:Fin N,actualSplitPairedRealRow k (actualSplitLowerAngle θ)
        (actualSplitUpperAngle θ) x δ i=0),
      let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
      let z:=actualExpCartanLogPoint w
      let Y:=actualPhysicalAngleFugacity θ
      let a:=actualSplitLowerAngle θ
      let b:=actualSplitUpperAngle θ
      let g:=actualSplitPairedSlope a b x δ
      |Real.log ‖handleElement k 1 Y (lowerTuple z) (upperTuple z)‖-
        2*Real.log (pairedCSSchur (k:ℝ) g).det-
        actualSplitSignedHandleObservable k a b x δ|≤
          (N:ℝ)*(C+2*Real.log (1+(N:ℝ)^2*actualSplitAngularRowRatio a b/2)):=by
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  have Param:actualSplitNaturalParameters a b:=(actual_split_centered_parameters θ P Bal).1
  obtain ⟨C,C0,Error⟩:=actual_split_signed_handle_error k θ P Bal
  refine ⟨C,C0,?_⟩
  intro N x δ OK Act RE
  dsimp only
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
  let z:=actualExpCartanLogPoint w
  let Y:=actualPhysicalAngleFugacity θ
  let g:=actualSplitPairedSlope a b x δ
  let A:ℝ:=(pairedNormalizedH g).det
  let S:ℝ:=(pairedCSSchur (k:ℝ) g).det
  let F:ℝ:=Real.log ‖handleElement k 1 Y (lowerTuple z) (upperTuple z)‖
  let O:=actualSplitSignedHandleObservable k a b x δ
  change |F-2*Real.log S-O|≤_
  have E:=Error x δ OK Act RE
  change |F-2*Real.log (actualSplitPoleRemovedDet k θ x δ)-O|≤C*(N:ℝ) at E
  have J:=actual_split_pole_removed_Schur hk θ P Bal x δ OK Act
  change actualSplitPoleRemovedDet k θ x δ=A*S at J
  obtain ⟨_,AL,AU⟩:=actual_split_normalized_angular_factor a b Param x δ OK
  change 1≤A at AL
  change A≤(1+(N:ℝ)^2*actualSplitAngularRowRatio a b/2)^N at AU
  have AP:0<A:=zero_lt_one.trans_le AL
  obtain ⟨_,SP⟩:=actual_paired_CS_Schur_positive k hk g
    (actual_split_paired_slope_anti a b x δ)
    (actual_split_paired_slope_dissipates a b Param x δ OK)
  change 0<S at SP
  rw [J,Real.log_mul AP.ne' SP.ne'] at E
  have L:0≤Real.log A:=Real.log_nonneg AL
  have U:=Real.log_le_log AP AU
  rw [Real.log_pow] at U
  calc
    _=|(F-2*(Real.log A+Real.log S)-O)+2*Real.log A|:=by congr 1;ring
    _≤|F-2*(Real.log A+Real.log S)-O|+|2*Real.log A|:=abs_add_le _ _
    _≤C*(N:ℝ)+2*Real.log A:=by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) L)]
      exact add_le_add E le_rfl
    _≤_:=by nlinarith [U]

#print axioms actual_split_physical_Schur_handle_error
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
