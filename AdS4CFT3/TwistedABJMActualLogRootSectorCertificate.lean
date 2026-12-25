import AdS4CFT3.TwistedABJMActualQuantitativeLogRootCertificate
import AdS4CFT3.TwistedABJMActualCartanResidualSectorMatch
/-! # Predict the actual determinant sector of a rigorously certified nearby root

In the supremum norm of the 2N logarithmic Cartan coordinates, a correction
of radius r alters the unwrapped relative Cartan sum by at most 2Nr. If
2kNr+3Nε<2π, the winding integer read from the genuine multiplicative
residual of the candidate must be the exact integer of the certified
nearby active physical vacuum. The hypotheses combine the original
finite-rank root certificate with microscopic winding precision.

This distinguishes a candidate-level residual diagnostic, a proved exact
root, and its actual center-neutral determinant charge. Neither a
uniform large-N inverse estimate nor exhaustiveness of the full spectrum
is asserted here.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Metric Complex Finset
variable {N k:ℕ}{τ η:ℂ}{Y:Flavors}

theorem actual_relative_log_sum_sup_norm_bound(l w:CoeffPoint N):
    ‖actualRelativeUnwrappedLog (lowerTuple l) (upperTuple l)-
      actualRelativeUnwrappedLog (lowerTuple w) (upperTuple w)‖≤2*(N:ℝ)*‖l-w‖:=by
  unfold actualRelativeUnwrappedLog
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑i:Fin N,‖(upperTuple l i-lowerTuple l i)-(upperTuple w i-lowerTuple w i)‖:=
      norm_sum_le _ _
    _≤∑_:Fin N,2*‖l-w‖:=by
      apply sum_le_sum
      intro i hi
      change ‖(l (.inr i)-l (.inl i))-(w (.inr i)-w (.inl i))‖≤_
      rw [show (l (.inr i)-l (.inl i))-(w (.inr i)-w (.inl i))=
        (l (.inr i)-w (.inr i))-(l (.inl i)-w (.inl i)) by ring]
      have L:‖l (.inl i)-w (.inl i)‖≤‖l-w‖:=norm_le_pi_norm (l-w) (.inl i)
      have U:‖l (.inr i)-w (.inr i)‖≤‖l-w‖:=norm_le_pi_norm (l-w) (.inr i)
      exact (norm_sub_le _ _).trans (by linarith)
    _=_:=by simp;ring

theorem actual_log_candidate_active_sector_certificate(hk:0<k)(ny:∀a,Y a≠0)
    (l:CoeffPoint N)(T:Complex.exp η=τ)
    {r:ℝ}(r0:0≤r){c:ℝ≥0}(c1:c<1)(B:CoeffPoint N→L[ℂ]CoeffPoint N)
    (BI:Function.Injective B)
    (D:‖B (actualLogMultiplicativeResidual k τ Y l)‖≤(1-(c:ℝ))*r)
    (R:∀y∈closedBall l r,actualLogChartRegular Y y)
    (X:∀y∈closedBall l r,actualLogChartDistinct y)
    (Q:∀y∈closedBall l r,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) y)‖₊≤c)
    {ε:ℝ}(εhalf:ε≤1/2)(Err:‖actualLogMultiplicativeResidual k τ Y l‖≤ε)
    (Prec:2*(k:ℝ)*(N:ℝ)*r+3*(N:ℝ)*ε<2*Real.pi):
    ∃y∈closedBall l r,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint y)∧
      ‖y-l‖≤‖B (actualLogMultiplicativeResidual k τ Y l)‖/(1-(c:ℝ))∧
      (∃m:ℤ,‖(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog (lowerTuple l) (upperTuple l)-
          (m:ℂ)*(2*(Real.pi:ℂ)*I)‖≤3*(N:ℝ)*ε∧
        actualRootNormalizedDet (Complex.exp (η/k)) (actualExpCartanLogPoint y)=
          Complex.exp ((m:ℂ)*(2*(Real.pi:ℂ)*I)/(k:ℂ)))∧
      ∀z∈closedBall l r,solutions k τ Y (lowerTuple (actualExpCartanLogPoint z))
        (upperTuple (actualExpCartanLogPoint z))→z=y:=by
  obtain ⟨y,hy,V,P,U⟩:=actual_log_candidate_active_root_certificate ny l r0 c1 B BI D R X Q
  refine ⟨y,hy,V,P,?_,U⟩
  have L(i:Fin N):‖actualLowerCartanRow k Y (actualExpCartanLogPoint l) i-1‖≤ε:=
    (norm_le_pi_norm (actualLogMultiplicativeResidual k τ Y l) (.inl i)).trans Err
  have H(j:Fin N):‖actualUpperCartanRow k τ Y (actualExpCartanLogPoint l) j-1‖≤ε:=
    (norm_le_pi_norm (actualLogMultiplicativeResidual k τ Y l) (.inr j)).trans Err
  have rad:‖l-y‖≤r:=by rw [norm_sub_rev,←dist_eq_norm];exact hy
  have P':(k:ℝ)*‖actualRelativeUnwrappedLog (lowerTuple l) (upperTuple l)-
      actualRelativeUnwrappedLog (lowerTuple y) (upperTuple y)‖+3*(N:ℝ)*ε<2*Real.pi:=by
    have E:=actual_relative_log_sum_sup_norm_bound l y
    have NN:0≤2*(N:ℝ):=by positivity
    have nk:0≤(k:ℝ):=by positivity
    have A:=mul_le_mul_of_nonneg_left rad NN
    have B:=mul_le_mul_of_nonneg_left (E.trans A) nk
    nlinarith
  exact actual_cartan_candidate_sector_certified hk εhalf L H
    (lowerTuple l) (upperTuple l) (lowerTuple y) (upperTuple y)
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) T V.1.2.2.1 V.1.2.2.2 P'

#print axioms actual_log_candidate_active_sector_certificate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
