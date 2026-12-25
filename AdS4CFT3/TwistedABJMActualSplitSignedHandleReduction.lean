import AdS4CFT3.TwistedABJMActualSplitFullShortHandle
import AdS4CFT3.TwistedABJMActualSplitSmoothHandleSelector
/-!
# True selected finite handle reduced to signed CS/short pair rows

After the exact double residue is replaced by its smooth
selector, the original on-shell real equation eliminates the
self force. The entire diagonal error is the continuous
finite-site entropy residual; no control of the absolute self
wall forces is required, including collapsed-doublet chambers.
The remaining determinant is exactly the true self-pole-
removed determinant, not postulated smaller.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
variable {N k:ℕ}

def actualSplitSignedHandleObservable(k:ℕ)(a b:ℝ)(x δ:ActualPairedRealPoint N):ℝ:=
    (∑i:Fin N,actualSplitHandleSelector a b (δ i)*((k:ℝ)*x i))+
    ∑i:Fin N,∑j∈univ.erase i,
      (actualSplitShortHandleKernel a b (actualPairedRadialDiff x i j)
        (actualPairedAngleAvg δ i j) ((δ j-δ i)/2)+
        actualSplitHandleSelector a b (δ i)*actualSplitPairedR a b x δ i j)

lemma actual_split_signed_diagonal_row(k:ℕ)(a b:ℝ)(x δ:ActualPairedRealPoint N)
    (P:actualSplitNaturalParameters a b)(OK:δ∈actualSplitPairedAllowed N a b)
    (RealEq:∀i:Fin N,actualSplitPairedRealRow k a b x δ i=0)(i:Fin N):
    Real.log (actualSplitDoubleWallResidue a b (δ i))=
      actualSplitWallEntropyResidual a b (δ i)+
      actualSplitHandleSelector a b (δ i)*((k:ℝ)*x i+
        ∑j∈univ.erase i,actualSplitPairedR a b x δ i j):=by
  have R:=RealEq i
  unfold actualSplitPairedRealRow at R
  rw [←sum_erase_add _ _ (mem_univ i)] at R
  have D:actualSplitPairedR a b x δ i i=actualSplitRealMatter a b 0 (δ i):=by
    unfold actualSplitPairedR
    rw [show actualPairedRadialDiff x i i=0 by simp [actualPairedRadialDiff],
      show actualPairedAngleAvg δ i i=δ i by unfold actualPairedAngleAvg;ring]
  rw [D] at R
  have E:actualSplitRealMatter a b 0 (δ i)= -((k:ℝ)*x i+∑j∈univ.erase i,
      actualSplitPairedR a b x δ i j):=by linarith
  have H:=actual_split_wall_log_selector_exact a b (δ i) P (OK i)
  rw [E] at H
  linarith

theorem actual_split_signed_handle_exact(k:ℕ)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ))
    (Act:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ)
      (actualExpCartanLogPoint (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ)))
    (RealEq:∀i:Fin N,actualSplitPairedRealRow k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) x δ i=0):
    let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
    let z:=actualExpCartanLogPoint w
    let Y:=actualPhysicalAngleFugacity θ
    let a:=actualSplitLowerAngle θ
    let b:=actualSplitUpperAngle θ
    Real.log ‖handleElement k 1 Y (lowerTuple z) (upperTuple z)‖=
      2*Real.log (actualSplitPoleRemovedDet k θ x δ)+actualSplitSignedHandleObservable k a b x δ+
      ∑i:Fin N,actualSplitWallEntropyResidual a b (δ i):=by
  dsimp only
  rw [actual_split_full_short_handle k θ P Bal x δ OK Act]
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  have Param:actualSplitNaturalParameters a b:=(actual_split_centered_parameters θ P Bal).1
  change 2*Real.log (actualSplitPoleRemovedDet k θ x δ)+
    (∑i:Fin N,Real.log (actualSplitDoubleWallResidue a b (δ i)))+
    (∑i:Fin N,∑j∈univ.erase i,actualSplitShortHandleKernel a b
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j) ((δ j-δ i)/2))=
    2*Real.log (actualSplitPoleRemovedDet k θ x δ)+actualSplitSignedHandleObservable k a b x δ+
      ∑i:Fin N,actualSplitWallEntropyResidual a b (δ i)
  have E:(∑i:Fin N,Real.log (actualSplitDoubleWallResidue a b (δ i)))=
    ∑i:Fin N,(actualSplitWallEntropyResidual a b (δ i)+
      actualSplitHandleSelector a b (δ i)*((k:ℝ)*x i+
        ∑j∈univ.erase i,actualSplitPairedR a b x δ i j)) :=
    sum_congr rfl (fun i _=>actual_split_signed_diagonal_row k a b x δ Param OK RealEq i)
  rw [E]
  simp_rw [Finset.sum_add_distrib,mul_add]
  unfold actualSplitSignedHandleObservable
  simp_rw [Finset.sum_add_distrib,Finset.mul_sum]
  ring

theorem actual_split_signed_handle_error(k:ℕ)(θ:Fin 4→ℝ)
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
      |Real.log ‖handleElement k 1 Y (lowerTuple z) (upperTuple z)‖-
        2*Real.log (actualSplitPoleRemovedDet k θ x δ)-
        actualSplitSignedHandleObservable k a b x δ|≤C*(N:ℝ):=by
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  have Param:actualSplitNaturalParameters a b:=(actual_split_centered_parameters θ P Bal).1
  obtain ⟨C,C0,Bound⟩:=actual_split_wall_log_selector_bounded a b Param
  refine ⟨C,C0,?_⟩
  intro N x δ OK Act RealEq
  dsimp only
  rw [actual_split_signed_handle_exact k θ P Bal x δ OK Act RealEq]
  change |(2*Real.log (actualSplitPoleRemovedDet k θ x δ)+
    actualSplitSignedHandleObservable k a b x δ+∑i:Fin N,actualSplitWallEntropyResidual a b (δ i))-
    2*Real.log (actualSplitPoleRemovedDet k θ x δ)-actualSplitSignedHandleObservable k a b x δ|≤_
  rw [show (2*Real.log (actualSplitPoleRemovedDet k θ x δ)+actualSplitSignedHandleObservable k a b x δ+
    ∑i:Fin N,actualSplitWallEntropyResidual a b (δ i))-2*Real.log (actualSplitPoleRemovedDet k θ x δ)-
      actualSplitSignedHandleObservable k a b x δ=∑i:Fin N,actualSplitWallEntropyResidual a b (δ i) by ring]
  calc
    _≤∑i:Fin N,|actualSplitWallEntropyResidual a b (δ i)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_i:Fin N,C:=sum_le_sum (fun i _=>by
      rw [←actual_split_wall_log_selector_exact a b (δ i) Param (OK i)]
      exact Bound _ (OK i))
    _=_:=by simp [nsmul_eq_mul,mul_comm]

#print axioms actual_split_signed_handle_exact
#print axioms actual_split_signed_handle_error
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
