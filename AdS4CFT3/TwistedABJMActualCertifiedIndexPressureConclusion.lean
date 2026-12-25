import AdS4CFT3.TwistedABJMActualCertifiedComplexIndexTransfer
/-! # Conditional full complex index pressure from actually certified candidates

A family of actual finite candidate centers with independent certified
active/distinct orbit corrections gives a genuine complete-index bound,
including omitted physical orbit budget. If all ranks have
   ||Σ C|| ≥ γ Σ||C||,
   complex individual relative errors ≤ε,
   omitted absolute budget ≤θ Σ||C||,
then fixed positive γ−ε−θ implies
 (γ−ε−θ) Σ||C|| ≤ ||original full active index||
                    ≤ (1+ε+θ) Σ||C||.
Thus their normalized log pressure difference tends to zero at N√N.
This is the exact conditional signed conclusion; verifying the
physical candidate coherence and omitted-spectrum bound is still
necessary. Mere existence and individual absolute-pressure transfer
do not imply these hypotheses.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_certified_complex_index_two_sided {I:Type*}[Fintype I]
    (l w:I→CoeffPoint N)(h:I→ℝ)
    (V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a)))
    (W:∀a,w a∈Metric.closedBall (l a) (h a))
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (R:∀a,actualLogChartRegular Y (l a))(X:∀a,actualLogChartDistinct (l a))
    (J:∀a,(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint (l a)))
      (upperTuple (actualExpCartanLogPoint (l a)))).det≠0)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (ny:∀a,Y a≠0)(Bal:balanced Y)(HL:PhysicalHalfLift Y H){ε γ θ:ℝ}
    (Err:∀a,‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))/
      rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))-1‖≤ε)
    (Omit:actualCertifiedOmittedAbsoluteBudget g n ny Bal H w V≤θ*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l)
    (Phase:γ*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤‖actualCertifiedCandidateSum g n k τ Y H l‖):
    (γ-ε-θ)*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤
      ‖originalActiveAllGenusIndex g n Bn N k τ ny Bal H‖∧
      ‖originalActiveAllGenusIndex g n Bn N k τ ny Bal H‖≤
        (1+ε+θ)*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l:=by
  constructor
  · exact actual_certified_complex_ratio_index_lower_bound l w h V W S R X J g n Bn ny Bal HL Err Omit Phase
  · let Z:=originalActiveAllGenusIndex g n Bn N k τ ny Bal H
    let C:=actualCertifiedCandidateSum g n k τ Y H l
    let A:=actualCertifiedCandidateAbsoluteBudget g n k τ Y H l
    have E(a:I):‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))-
        rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖≤
          ε*‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖:=by
      let x:=rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))
      let y:=rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))
      have yn:y≠0:=actual_offshell_representative_weight_nonzero g n HL (l a) (R a) (X a) (J a)
      change ‖x-y‖≤ε*‖y‖
      rw [show x-y=(x/y-1)*y by field_simp [yn],norm_mul]
      exact mul_le_mul_of_nonneg_right (Err a) (norm_nonneg _)
    have B:=actual_certified_original_index_error_bound l w h V W S g n Bn ny Bal (H:=H)
    have D:(∑a:I,‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))-
        rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))‖)≤ε*A:=by
      unfold A actualCertifiedCandidateAbsoluteBudget;rw [mul_sum];exact sum_le_sum fun a _=>E a
    have Cb:‖C‖≤A:=norm_sum_le _ _
    have ZC:‖Z-C‖≤ε*A+θ*A:=B.trans (add_le_add D Omit)
    have Za:‖Z‖≤‖Z-C‖+‖C‖:=by simpa only [sub_add_cancel] using norm_add_le (Z-C) C
    change ‖Z‖≤(1+ε+θ)*A
    linarith

theorem actual_index_log_pressure_of_uniform_relative_envelope(gap cap:ℝ)
    (gap0:0<gap)(cap0:0<cap)(Z:ℕ→ℂ)(A:ℕ→ℝ)
    (A0:∀N,0<A N)
    (L:∀N,gap*A N≤‖Z N‖)(U:∀N,‖Z N‖≤cap*A N):
    Tendsto (fun N:ℕ=>|Real.log ‖Z N‖-Real.log (A N)|/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  let C:=|Real.log gap|+|Real.log cap|
  have B(N:ℕ):|Real.log ‖Z N‖-Real.log (A N)|≤C:=by
    have zp:0<‖Z N‖:=(mul_pos gap0 (A0 N)).trans_le (L N)
    have l:=Real.log_le_log (mul_pos gap0 (A0 N)) (L N)
    have u:=Real.log_le_log zp (U N)
    rw [Real.log_mul gap0.ne' (A0 N).ne'] at l
    rw [Real.log_mul cap0.ne' (A0 N).ne'] at u
    have G:=le_abs_self (Real.log cap)
    have H:=neg_abs_le (Real.log gap)
    dsimp [C]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (Real.log cap)],by linarith [abs_nonneg (Real.log gap)]⟩
  -- NB use actual positive scale N√N, not an inferred asymptotic normalization.
  have hs:=Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop)
  have ht:Tendsto (fun N:ℕ=>(N:ℝ)*Real.sqrt N) atTop atTop:=
    Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hs
  have E: Tendsto (fun N:ℕ=>C/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop ht
  exact squeeze_zero' (.of_forall (fun N=>div_nonneg (abs_nonneg _) (by positivity)))
    (.of_forall (fun N=>div_le_div_of_nonneg_right (B N) (by positivity))) E
#print axioms actual_certified_complex_index_two_sided
#print axioms actual_index_log_pressure_of_uniform_relative_envelope
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
