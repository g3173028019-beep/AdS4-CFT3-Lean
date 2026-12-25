import AdS4CFT3.TwistedABJMActualAllGenusLogCorrectionBound
import AdS4CFT3.TwistedABJMActualCandidateRootHandlePressureTransfer
/-! # Fixed physical genus/flux weight pressure stability

At any fixed genus g and integral magnetic vector n, the actual
Ramond representative log-modulus correction between candidate and
true certified root is o(N√N) under the same explicit local accuracy
conditions as for the universal handle. This includes the real
physical half-lift (Y=H² with product H=−1), true unsquared gauge
factor and each of the four independently weighted Ramond factors.
For balanced flux this representative at the certified root is
precisely one actual Weyl-orbital weight in the complete physical
sum. No statement about phase coherence or complete spectrum
dominance follows from a single realized orbital contribution.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Set Metric

theorem actual_all_genus_original_pressure_correction(g:ℕ)(n:Fin 4→ℤ)
    (k:ℕ)(τ:ℕ→ℂ)(Y H:ℕ→Flavors)(l w:(N:ℕ)→CoeffPoint N)
    (B:(N:ℕ)→CoeffPoint N→L[ℂ]CoeffPoint N)
    (U:∀N a,‖Y N a‖=1)(ny:∀N a,Y N a≠0)(HL:∀N,PhysicalHalfLift (Y N) (H N))
    (R:∀N,actualLogChartRegular (Y N) (l N))(W:∀N,actualLogChartRegular (Y N) (w N))
    (X:∀N,actualLogChartDistinct (l N))(X':∀N,actualLogChartDistinct (w N))
    {c:ℝ≥0}(c1:c<1)
    (Ql:∀N,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B N).comp
      (fderiv ℂ (actualLogMultiplicativeResidual k (τ N) (Y N)) (l N))‖₊≤c)
    (Qw:∀N,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B N).comp
      (fderiv ℂ (actualLogMultiplicativeResidual k (τ N) (Y N)) (w N))‖₊≤c)
    (h qC qW:ℕ→ℝ)(D:∀N,‖w N-l N‖≤h N)
    (qCh:∀N,qC N≤1/2)(qWh:∀N,qW N≤1/2)
    (QC:∀N,actualNormalizedChiralRelativeErrors (Y N) (l N) (w N) (qC N))
    (QL:∀N,actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint (l N)))
      (lowerTuple (actualExpCartanLogPoint (w N))) (qW N))
    (QU:∀N,actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint (l N)))
      (upperTuple (actualExpCartanLogPoint (w N))) (qW N))
    (hLim:Tendsto (fun N:ℕ=>h N*Real.sqrt N) atTop (𝓝 0))
    (cLim:Tendsto (fun N:ℕ=>qC N*Real.sqrt N) atTop (𝓝 0))
    (wLim:Tendsto (fun N:ℕ=>qW N*Real.sqrt N) atTop (𝓝 0)):
    Tendsto (fun N:ℕ=>
      |Real.log ‖rootRepresentativeWeight g n k (τ N) (Y N) (H N) (actualExpCartanLogPoint (w N))‖-
        Real.log ‖rootRepresentativeWeight g n k (τ N) (Y N) (H N) (actualExpCartanLogPoint (l N))‖|/
          ((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  let J(N:ℕ):ℝ:=
      |Real.log ‖(originalJacobian k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (w N)))
          (upperTuple (actualExpCartanLogPoint (w N)))).det‖-
        Real.log ‖(originalJacobian k (τ N) (Y N) (lowerTuple (actualExpCartanLogPoint (l N)))
          (upperTuple (actualExpCartanLogPoint (l N)))).det‖|
  let t:ℝ:=|(g:ℝ)-1|
  let F:=physicalFluxExponentMagnitude g n
  have E:Tendsto (fun N:ℕ=>J N/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=
    actual_preconditioned_original_determinant_pressure_correction k τ Y l w B ny R W c1 Ql Qw
  have Bnd:=((E.add (wLim.const_mul 3)).const_mul t).add ((hLim.add (cLim.const_mul (3/2:ℝ))).const_mul F)
  simp only [mul_zero,add_zero] at Bnd
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (abs_nonneg _) (by positivity))) _ Bnd
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:0<Real.sqrt N:=Real.sqrt_pos_of_pos n0
  have E₁:=actual_preconditioned_original_det_nonzero (ny N) (l N) (R N) (B N) c1 (Ql N)
  have E₂:=actual_preconditioned_original_det_nonzero (ny N) (w N) (W N) (B N) c1 (Qw N)
  have K:=actual_all_genus_log_weight_correction_bound g n (U N) (ny N) (HL N)
    (l N) (w N) (R N) (W N) (X N) (X' N) E₁ E₂ (D N) (qCh N) (qWh N) (QC N) (QL N) (QU N)
  change _≤t*(J N/((N:ℝ)*Real.sqrt N)+3*(qW N*Real.sqrt N))+
    F*(h N*Real.sqrt N+(3/2:ℝ)*(qC N*Real.sqrt N))
  calc
    _≤(t*(J N+3*(N:ℝ)^2*qW N)+F*((N:ℝ)^2*h N+(3/2:ℝ)*(N:ℝ)^2*qC N))/((N:ℝ)*Real.sqrt N):=
      div_le_div_of_nonneg_right K (mul_pos n0 s0).le
    _=_:=by field_simp [n0.ne',s0.ne'];rw [Real.sq_sqrt n0.le];ring

theorem actual_candidate_all_genus_pressure_realized(g:ℕ)(n:Fin 4→ℤ)
    (k:ℕ)(τ:ℕ→ℂ)(Y H:ℕ→Flavors)(l:(N:ℕ)→CoeffPoint N)
    (B:(N:ℕ)→CoeffPoint N→L[ℂ]CoeffPoint N)(h d s K:ℕ→ℝ)
    (Uy:∀N a,‖Y N a‖=1)(ny:∀N a,Y N a≠0)(HL:∀N,PhysicalHalfLift (Y N) (H N))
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
      (∀N,w N∈closedBall (l N) (h N)∧ActiveOriginalVacuum k (τ N) (Y N) (actualExpCartanLogPoint (w N))∧
        ‖w N-l N‖≤‖B N (actualLogMultiplicativeResidual k (τ N) (Y N) (l N))‖/(1-(c:ℝ)))∧
      Tendsto (fun N:ℕ=>
      |Real.log ‖rootRepresentativeWeight g n k (τ N) (Y N) (H N) (actualExpCartanLogPoint (w N))‖-
        Real.log ‖rootRepresentativeWeight g n k (τ N) (Y N) (H N) (actualExpCartanLogPoint (l N))‖|/
          ((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  obtain ⟨w,hw,_⟩:=actual_candidate_handle_pressure_realized k τ Y l B h d s K Uy ny h0 h16 d0 d38 s0 s1 K0
    P L U qCh qWh C BI c1 D Q hLim cLim wLim
  refine ⟨w,hw,?_⟩
  have Weyl(N:ℕ):actualLogWeylCenterMargin (l N) (h N):=by
    apply actual_weyl_center_margin_from_radial_spacing (l N) (h0 N) (s0 N) (s1 N) _ (L N) (U N)
    have E:=qWh N
    rw [div_le_iff₀ (s0 N)] at E
    linarith [s0 N]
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
    actual_mixed_chiral_factor_relative_errors (Uy N) (l N) (w N) (h0 N) (h16 N) (d0 N) (d38 N) (hw N).1 (P N)
  have QW(N:ℕ):actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint (l N)))
      (lowerTuple (actualExpCartanLogPoint (w N))) (8*h N/s N)∧
    actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint (l N)))
      (upperTuple (actualExpCartanLogPoint (w N))) (8*h N/s N):=
    actual_radial_spacing_vector_relative_errors (l N) (w N) (h0 N)
      (by linarith [h16 N]) (s0 N) (s1 N) (hw N).1 (L N) (U N)
  exact actual_all_genus_original_pressure_correction g n k τ Y H l w B Uy ny HL
    (fun N=>R N _ (mem_closedBall_self (h0 N))) (fun N=>R N _ (hw N).1)
    (fun N=>X N _ (mem_closedBall_self (h0 N))) (fun N=>X N _ (hw N).1) c1
    (fun N=>G N _ (mem_closedBall_self (h0 N))) (fun N=>G N _ (hw N).1)
    h (fun N=>8*h N/d N) (fun N=>8*h N/s N)
    (fun N=>by rw [←dist_eq_norm];exact (hw N).1) qCh qWh QC
    (fun N=>(QW N).1) (fun N=>(QW N).2) hLim cLim wLim

#print axioms actual_candidate_all_genus_pressure_realized
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
