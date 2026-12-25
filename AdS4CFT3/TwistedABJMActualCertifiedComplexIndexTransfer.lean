import AdS4CFT3.TwistedABJMActualCertifiedFamilySignedCompetition
import AdS4CFT3.TwistedABJMActualSignedWeightRelativeCorrection
import AdS4CFT3.TwistedABJMActualHandleRootCorrectionPressure
/-! # Transfer actual finite candidate complex ratios to the complete index

The original candidate weights need nonzero off-shell determinant,
matter regularity and Weyl distinctness; they need NOT be exact
vacua. These are precisely the candidate-side conditions certified
in the previous logarithmic root results. Therefore the exact
complex relative orbit error bound transfers to the original signed
complete index with only the explicit omitted-orbit budget and
candidate phase floor left over. This is an actual physical index
statement, not a replacement of complex weights by their moduli.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_offshell_representative_weight_nonzero(g:ℕ)(n:Fin 4→ℤ)
    (HL:PhysicalHalfLift Y H)(l:CoeffPoint N)(R:actualLogChartRegular Y l)(X:actualLogChartDistinct l)
    (J:(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det≠0):
    rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint l)≠0:=by
  let z:=actualExpCartanLogPoint l
  have W:vectorWeyl (lowerTuple z)*vectorWeyl (upperTuple z)≠0:=
    mul_ne_zero (prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr
      (fun j _=>actual_vector_entry_nonzero _ X.1 R.1 i j))) (prod_ne_zero_iff.mpr
      (fun i _=>prod_ne_zero_iff.mpr (fun j _=>actual_vector_entry_nonzero _ X.2 R.2.1 i j)))
  have G:physicalGaugeFactor k τ Y z≠0:=div_ne_zero J W
  have M(a:Fin 4):liftedMatterProducts H (chosenLowerGaugeLift z) (chosenUpperGaugeLift z) a≠0:=
    liftedMatterProducts_nonzero HL (chosenLowerGaugeLift_square z) (chosenUpperGaugeLift_square z)
      R.1 R.2.1 (fun i j=>regular_homogeneous_edge (R.1 i) (R.2.2 i j)) a
  unfold rootRepresentativeWeight actualAllGenusLiftedTerm
  exact mul_ne_zero (zpow_ne_zero _ G) (prod_ne_zero_iff.mpr (fun a _=>zpow_ne_zero _ (M a)))

theorem actual_certified_complex_ratio_index_lower_bound {I:Type*}[Fintype I]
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
    (Omit:actualCertifiedOmittedAbsoluteBudget g n ny Bal H w V≤
      θ*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l)
    (Phase:γ*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤
      ‖actualCertifiedCandidateSum g n k τ Y H l‖):
    (γ-ε-θ)*actualCertifiedCandidateAbsoluteBudget g n k τ Y H l≤
      ‖originalActiveAllGenusIndex g n Bn N k τ ny Bal H‖:=by
  apply actual_certified_signed_index_lower_bound l w h V W S g n Bn ny Bal _ Omit Phase
  intro a
  let x:=rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (w a))
  let y:=rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint (l a))
  have yn:y≠0:=actual_offshell_representative_weight_nonzero g n HL (l a) (R a) (X a) (J a)
  have E:x-y=(x/y-1)*y:=by field_simp [yn] <;> ring
  change ‖x-y‖≤ε*‖y‖
  rw [E,norm_mul]
  exact mul_le_mul_of_nonneg_right (Err a) (norm_nonneg _)

#print axioms actual_offshell_representative_weight_nonzero
#print axioms actual_certified_complex_ratio_index_lower_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
