import AdS4CFT3.TwistedABJMActualCertifiedIndexPressureConclusion
import AdS4CFT3.TwistedABJMActualCandidateRootHandlePressureTransfer
/-! # Finite candidate measurements to complete physical signed-index certificate

Each member of a finite candidate family has its own actual log ball,
compact divisor clearance, same-node radial spacing, genuine row
derivative variation budget, and preconditioner. The true mixed
radial root certificate constructs active exact roots. Radial center
separation ensures distinct actual Weyl orbits, and the complex
Jacobian/Ramond product bounds give a uniform relative weight error.
These are only finite candidate-side hypotheses.

For the constructed true family, one remaining condition on the
actual omitted active spectrum suffices for the complete signed
index envelope: its absolute budget is ≤θ times the candidate
absolute budget. If measured candidate phase floor is γ, relative
weight error bound ε, the full index lies between
(γ−ε−θ) and (1+ε+θ) times that absolute budget. This is not a
claim that the omitted-spectrum bound or phase floor is automatic.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Metric
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualFamilyDetRelativeBudget(N:ℕ)(B:CoeffPoint N→L[ℂ]CoeffPoint N)(K:ℝ)(c:ℝ≥0):ℝ:=
  (1+‖B‖*K/(1-(c:ℝ)))^(2*N)-1

theorem actual_candidate_family_complete_index_certificate {I:Type*}[Fintype I]
    (l:I→CoeffPoint N)(B:I→(CoeffPoint N→L[ℂ]CoeffPoint N))(h d s K:I→ℝ)
    (Uy:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(Bal:balanced Y)(HL:PhysicalHalfLift Y H)
    (h0:∀a,0≤h a)(h16:∀a,h a≤1/16)(d0:∀a,0<d a)(d38:∀a,d a≤3/8)
    (s0:∀a,0<s a)(s1:∀a,s a≤1)(K0:∀a,0≤K a)
    (P:∀a,actualCompactRadialClearance Y (l a) (d a+8*h a))
    (L:∀a,∀i j:Fin N,i≠j→s a≤|((l a) (.inl i)).re-((l a) (.inl j)).re|)
    (U:∀a,∀i j:Fin N,i≠j→s a≤|((l a) (.inr i)).re-((l a) (.inr j)).re|)
    (S:∀a b,a≠b→actualRadialWeylSeparatedCenters (l a) (l b) (h a) (h b))
    (qCh:∀a,8*h a/d a≤1/2)(qWh:∀a,8*h a/s a≤1/2)
    (C:∀a u,actualMixedDerivativeRowBudget k τ Y (l a) (h a) (d a) u≤K a)
    (BI:∀a,Function.Injective (B a)){c:ℝ≥0}(c1:c<1)
    (D:∀a,‖B a (actualLogMultiplicativeResidual k τ Y (l a))‖≤(1-(c:ℝ))*h a)
    (Q:∀a,‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B a).comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) (l a))‖+‖B a‖*K a≤(c:ℝ))
    (Wh:∀a,actualCombinedVectorRelativeBudget N (8*h a/s a)≤1/2)
    (Gh:∀a,actualGaugeRelativeBudget N (actualFamilyDetRelativeBudget N (B a) (K a) c) (8*h a/s a)≤1/2)
    (Mh:∀a,actualRamondProductRelativeBudget N (h a) (8*h a/d a)≤1/2)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))){ε γ:ℝ}
    (E:∀a,actualSignedWeightRelativeBudget g n
      (actualGaugeRelativeBudget N (actualFamilyDetRelativeBudget N (B a) (K a) c) (8*h a/s a))
      (actualRamondProductRelativeBudget N (h a) (8*h a/d a))≤ε)
    (Phase:γ*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤‖actualCertifiedCandidateSum g n k τ Y H l‖):
    ∃(w:I→CoeffPoint N)(V:∀a,ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint (w a))),
      (∀a,w a∈closedBall (l a) (h a)) ∧ Function.Injective (actualCertifiedOrbit w V) ∧
      (∀a,‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))/
        rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))-1‖≤ε) ∧
      ∀θ:ℝ,actualCertifiedOmittedAbsoluteBudget g n ny Bal H w V≤θ*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l→
        (γ-ε-θ)*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤‖originalActiveAllGenusIndex g n Bn N k τ ny Bal H‖∧
        ‖originalActiveAllGenusIndex g n Bn N k τ ny Bal H‖≤(1+ε+θ)*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l:=by
  have Weyl(a:I):actualLogWeylCenterMargin (l a) (h a):=by
    apply actual_weyl_center_margin_from_radial_spacing (l a) (h0 a) (s0 a) (s1 a) _ (L a) (U a)
    have Z:=qWh a
    rw [div_le_iff₀ (s0 a)] at Z
    linarith [s0 a]
  have existsAt(a:I):∃w∈closedBall (l a) (h a),
      ActiveOriginalVacuum k τ Y (actualExpCartanLogPoint w):=by
    obtain ⟨w,hw,V,_,_⟩:=actual_mixed_candidate_active_root_certificate Uy ny (l a)
      (h0 a) (h16 a) (d0 a) (d38 a) (K0 a) (P a) (Weyl a) (C a) (B a) (BI a) c1 (D a) (Q a)
    exact ⟨w,hw,V⟩
  choose w hw V using existsAt
  have R(a:I)(y:CoeffPoint N)(hy:y∈closedBall (l a) (h a)):actualLogChartRegular Y y:=
    actual_mixed_radial_ball_regular Uy ny (l a) (h0 a) (h16 a) (d0 a) (d38 a) (P a) y hy
  have X(a:I)(y:CoeffPoint N)(hy:y∈closedBall (l a) (h a)):actualLogChartDistinct y:=
    actual_log_weyl_margin_distinct_ball (l a) (show h a≤1/2 by linarith [h16 a]) (Weyl a) y hy
  have G(a:I)(y:CoeffPoint N)(hy:y∈closedBall (l a) (h a)):
      ‖ContinuousLinearMap.id ℂ (CoeffPoint N)-(B a).comp
        (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) y)‖₊≤c:=
    actual_mixed_candidate_preconditioned_margin Uy ny (l a)
      (h0 a) (h16 a) (d0 a) (d38 a) (K0 a) (P a) (C a) (B a) (Q a) y hy
  have QC(a:I):actualNormalizedChiralRelativeErrors Y (l a) (w a) (8*h a/d a):=
    actual_mixed_chiral_factor_relative_errors Uy (l a) (w a) (h0 a) (h16 a) (d0 a) (d38 a) (hw a) (P a)
  have QW(a:I):actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint (l a)))
      (lowerTuple (actualExpCartanLogPoint (w a))) (8*h a/s a)∧
    actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint (l a)))
      (upperTuple (actualExpCartanLogPoint (w a))) (8*h a/s a):=
    actual_radial_spacing_vector_relative_errors (l a) (w a) (h0 a)
      (by linarith [h16 a]) (s0 a) (s1 a) (hw a) (L a) (U a)
  have Err(a:I):‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))/
      rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))-1‖≤ε:=by
    have Kb:=actual_mixed_candidate_derivative_ball_bound Uy ny (l a)
      (h0 a) (h16 a) (d0 a) (d38 a) (K0 a) (P a) (C a) (w a) (hw a)
    have E':=actual_physical_signed_weight_correction_from_jacobian_and_letters g n Bn HL ny
      (l a) (w a) (R a _ (mem_closedBall_self (h0 a))) (R a _ (hw a)) (B a) c1 (G a _ (mem_closedBall_self (h0 a)))
      (K0 a) (h0 a) (by linarith [h16 a] : h a≤1)
      (by
        have hs:=h0 a
        have hd:=d0 a
        positivity : 0≤8*h a/d a)
      (by
        have hs:=h0 a
        have hd:=s0 a
        positivity : 0≤8*h a/s a)
      (qCh a) Kb (by rw [←dist_eq_norm];exact hw a) (QC a) (QW a).1 (QW a).2 (Wh a) (Gh a) (Mh a)
    exact E'.trans (E a)
  refine ⟨w,V,hw,actual_certified_family_distinct_orbits l w h V hw S,Err,?_⟩
  intro θ Omit
  exact actual_certified_complex_index_two_sided l w h V hw S
    (fun a=>R a _ (mem_closedBall_self (h0 a)))
    (fun a=>X a _ (mem_closedBall_self (h0 a)))
    (fun a=>actual_preconditioned_original_det_nonzero ny (l a) (R a _ (mem_closedBall_self (h0 a)))
      (B a) c1 (G a _ (mem_closedBall_self (h0 a))))
    g n Bn ny Bal HL Err Omit Phase

#print axioms actual_candidate_family_complete_index_certificate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
