import AdS4CFT3.TwistedABJMActualHandleRootCorrectionPressure
import AdS4CFT3.TwistedABJMActualPhysicalHandleFactorMargins
import AdS4CFT3.TwistedABJMActualMixedCandidateRootCertificate
/-! # Constructive physical candidate-to-actual-root handle pressure transfer

At each rank check only the true finite center data: unit fugacities,
compact radial divisor clearance d+8h, radial spacing s≤1 with
8h/s≤1/2, finite mixed row derivative budget, measured preconditioner
defect and center residual correction. The radial spacing itself
supplies the Weyl ball margin. A single rank-wise strict defect c<1
then certifies an original active Bethe root in the candidate log ball.

If additionally the three accuracy scales h√N, (8h/d)√N and
(8h/s)√N tend to zero, the *true whole original handle* log pressure
of the selected actual root differs from the candidate by o(N√N).
This is a conditional constructive bridge from actual microscopic
trial data to a rigorously realized pressure, not a proof of the
specific continuum trial conditions or full-index dominance.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Set Metric
variable {N:ℕ}

theorem actual_weyl_center_margin_from_radial_spacing(l:CoeffPoint N){h s:ℝ}
    (h0:0≤h)(s0:0<s)(s1:s≤1)(H:8*h<s)
    (L:∀i j:Fin N,i≠j→s≤|(l (.inl i)).re-(l (.inl j)).re|)
    (U:∀i j:Fin N,i≠j→s≤|(l (.inr i)).re-(l (.inr j)).re|):
    actualLogWeylCenterMargin l h:=by
  intro i j ne
  have G(a b:CoeffIndex N)(P:s≤|(l b).re-(l a).re|):
      4*h*‖actualLogChartRatio l a b‖<‖actualLogChartRatio l a b-1‖:=by
    have R:0<‖actualLogChartRatio l a b‖:=norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have C:s/2*‖actualLogChartRatio l a b‖≤‖1-actualLogChartRatio l a b‖:=
      complex_radial_gap_relative (l a) (l b) s0 s1 P
    rw [norm_sub_rev]
    exact (mul_lt_mul_of_pos_right (by linarith :4*h<s/2) R).trans_le C
  exact ⟨G (.inl i) (.inl j) (L j i (Ne.symm ne)),G (.inr i) (.inr j) (U j i (Ne.symm ne))⟩

theorem actual_candidate_handle_pressure_realized
    (k:ℕ)(τ:ℕ→ℂ)(Y:ℕ→Flavors)(l:(N:ℕ)→CoeffPoint N)
    (B:(N:ℕ)→CoeffPoint N→L[ℂ]CoeffPoint N)(h d s K:ℕ→ℝ)
    (Uy:∀N a,‖Y N a‖=1)(ny:∀N a,Y N a≠0)
    (h0:∀N,0≤h N)(h16:∀N,h N≤1/16)
    (d0:∀N,0<d N)(d38:∀N,d N≤3/8)(s0:∀N,0<s N)(s1:∀N,s N≤1)(K0:∀N,0≤K N)
    (P:∀N,actualCompactRadialClearance (Y N) (l N) (d N+8*h N))
    (L:∀N,∀i j:Fin N,i≠j→s N≤|((l N) (.inl i)).re-((l N) (.inl j)).re|)
    (U:∀N,∀i j:Fin N,i≠j→s N≤|((l N) (.inr i)).re-((l N) (.inr j)).re|)
    (qCh:∀N,8*h N/d N≤1/2)(qWh:∀N,8*h N/s N≤1/2)
    (C:∀N u,actualMixedDerivativeRowBudget k (τ N) (Y N) (l N) (h N) (d N) u≤K N)
    (BI:∀N,Function.Injective (B N)){c:ℝ≥0}(c1:c<1)
    (D:∀N,‖B N (actualLogMultiplicativeResidual k (τ N) (Y N) (l N))‖≤(1-(c:ℝ))*h N)
    (Q:∀N,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B N).comp
      (fderiv ℂ (actualLogMultiplicativeResidual k (τ N) (Y N)) (l N))‖+‖B N‖*K N≤(c:ℝ))
    (hLim:Tendsto (fun N:ℕ=>h N*Real.sqrt N) atTop (𝓝 0))
    (cLim:Tendsto (fun N:ℕ=>(8*h N/d N)*Real.sqrt N) atTop (𝓝 0))
    (wLim:Tendsto (fun N:ℕ=>(8*h N/s N)*Real.sqrt N) atTop (𝓝 0)):
    ∃w:(N:ℕ)→CoeffPoint N,
      (∀N,w N∈closedBall (l N) (h N)∧ActiveOriginalVacuum k (τ N) (Y N) (actualExpCartanLogPoint (w N)) ∧
        ‖w N-l N‖≤‖B N (actualLogMultiplicativeResidual k (τ N) (Y N) (l N))‖/(1-(c:ℝ)))∧
      Tendsto (fun N:ℕ=>
        |Real.log ‖handleElement k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (w N)))
          (upperTuple (actualExpCartanLogPoint (w N)))‖-
        Real.log ‖handleElement k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (l N)))
          (upperTuple (actualExpCartanLogPoint (l N)))‖|/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  have Weyl(N:ℕ):actualLogWeylCenterMargin (l N) (h N):=by
    apply actual_weyl_center_margin_from_radial_spacing (l N) (h0 N) (s0 N) (s1 N) _ (L N) (U N)
    have E:=qWh N
    rw [div_le_iff₀ (s0 N)] at E
    linarith [s0 N]
  have existsAt(N:ℕ):∃w∈closedBall (l N) (h N),
      ActiveOriginalVacuum k (τ N) (Y N) (actualExpCartanLogPoint w)∧
      ‖w-l N‖≤‖B N (actualLogMultiplicativeResidual k (τ N) (Y N) (l N))‖/(1-(c:ℝ)):=by
    obtain ⟨w,hw,V,E,_⟩:=actual_mixed_candidate_active_root_certificate (Uy N) (ny N) (l N)
      (h0 N) (h16 N) (d0 N) (d38 N) (K0 N) (P N) (Weyl N) (C N) (B N) (BI N) c1 (D N) (Q N)
    exact ⟨w,hw,V,E⟩
  choose w hw V E using existsAt
  refine ⟨w,fun N=>⟨hw N,V N,E N⟩,?_⟩
  have R(N:ℕ)(y:CoeffPoint N)(hy:y∈closedBall (l N) (h N)):actualLogChartRegular (Y N) y:=
    actual_mixed_radial_ball_regular (Uy N) (ny N) (l N) (h0 N) (h16 N) (d0 N) (d38 N) (P N) y hy
  have X(N:ℕ)(y:CoeffPoint N)(hy:y∈closedBall (l N) (h N)):actualLogChartDistinct y:=
    actual_log_weyl_margin_distinct_ball (l N) (show h N≤1/2 by linarith [h16 N]) (Weyl N) y hy
  have G(N:ℕ)(y:CoeffPoint N)(hy:y∈closedBall (l N) (h N)):
      ‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B N).comp
        (fderiv ℂ (actualLogMultiplicativeResidual k (τ N) (Y N)) y)‖₊≤c:=
    actual_mixed_candidate_preconditioned_margin (Uy N) (ny N) (l N)
      (h0 N) (h16 N) (d0 N) (d38 N) (K0 N) (P N) (C N) (B N) (Q N) y hy
  have QC(N:ℕ):actualNormalizedChiralRelativeErrors (Y N) (l N) (w N) (8*h N/d N):=
    actual_mixed_chiral_factor_relative_errors (Uy N) (l N) (w N) (h0 N) (h16 N) (d0 N) (d38 N) (hw N) (P N)
  have QW(N:ℕ):actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint (l N)))
      (lowerTuple (actualExpCartanLogPoint (w N))) (8*h N/s N)∧
    actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint (l N)))
      (upperTuple (actualExpCartanLogPoint (w N))) (8*h N/s N):=
    actual_radial_spacing_vector_relative_errors (l N) (w N) (h0 N)
      (by linarith [h16 N]) (s0 N) (s1 N) (hw N) (L N) (U N)
  exact actual_original_handle_pressure_correction k τ Y l w B Uy ny
    (fun N=>R N _ (mem_closedBall_self (h0 N))) (fun N=>R N _ (hw N))
    (fun N=>X N _ (mem_closedBall_self (h0 N))) (fun N=>X N _ (hw N)) c1
    (fun N=>G N _ (mem_closedBall_self (h0 N))) (fun N=>G N _ (hw N))
    h (fun N=>8*h N/d N) (fun N=>8*h N/s N)
    (fun N=>by rw [←dist_eq_norm];exact hw N) qCh qWh QC
    (fun N=>(QW N).1) (fun N=>(QW N).2) hLim cLim wLim

#print axioms actual_candidate_handle_pressure_realized
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
