import AdS4CFT3.TwistedABJMActualComplementaryCompetitionPhysical
import AdS4CFT3.TwistedABJMActualCP45SelectedTransfer

/-! # Direct transfer of the archived literal selected coefficient to the
     actual canonical complementary competitor.

The independently kernel-checked CP45 literal formula normalization
and the actual exact old/new Weyl-center branch equivalence suffice.
No re-elaboration of the large historical dependency closure, no new
variational regularity or microscopic sampling premise. The archived
literal witness and its pressure limit remain explicit inputs in this
new named theorem (the original named CP45 theorem is not imported).
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

theorem actual_complementary_gap_cp45_base_limit {κ:ℕ}(hκ:0<κ)
    (v:∀m:ℕ,CoeffPoint (m+1))
    (V:∀m,cp45LiteralWindow actualComplementaryGapBase (v m))
    (L:∀m u,cp45LiteralFullLog κ actualComplementaryGapBase (v m) u=
      (actualSplitLegacyLabels (m+1) u:ℂ)*(2*(Real.pi:ℂ)*I))
    (H:Tendsto (fun m:ℕ=>Real.log ‖cp45LiteralHandle κ 1 (actualPhysicalAngleFugacity actualComplementaryGapBase)
      (actualExpCartanLogPoint (v m))‖/physicalExtensiveScale (m+1))
      atTop (𝓝 (cp45LiteralSelectedCoefficient κ actualComplementaryGapBase))):
    Tendsto (fun m:ℕ=>Real.log ‖actualComplementaryGapBaseWeight hκ m‖/physicalExtensiveScale m)
      atTop (𝓝 (selectedGenusThreePhysicalCoefficient κ actualComplementaryGapSample)):=by
  have CE:cp45LiteralSelectedCoefficient κ actualComplementaryGapBase=
      selectedGenusThreePhysicalCoefficient κ actualComplementaryGapSample:=by
    rw [actualComplementaryGapBase,actual_complementary_gap_angles]
    rfl
  rw [CE] at H
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply H.congr
  intro m
  let φ:=actualComplementaryGapBase
  let w:=actualSplitSelectedLog hκ (Nat.succ_pos m) φ
  have P:=actual_complementary_gap_base_physical
  obtain ⟨S,Lab,A⟩:=actual_split_selected_log_spec hκ (Nat.succ_pos m) φ P
  have VS:actualSplitCartanStrip φ (v m):=(cp45_literal_window_iff φ P.2 (v m)).mp (V m)
  have R:∀i,actualSplitLegacyRows κ φ (v m) i=(actualSplitLegacyLabels (m+1) i:ℂ)*(2*(Real.pi:ℂ)*I):=by
    rw [←cp45_literal_full_log_eq κ φ (v m)]
    exact L m
  have VR:=actual_split_strip_original_regular φ P.1 P.2 (v m) VS
  have Yn:∀a,actualPhysicalAngleFugacity φ a≠0:=fun _=>Complex.exp_ne_zero _
  have Eq:cp45LiteralHandle κ 1 (actualPhysicalAngleFugacity φ) (actualExpCartanLogPoint (v m))=
      actualComplementaryGapBaseWeight hκ (m+1):=by
    rw [cp45_literal_handle_eq κ 1 (actualPhysicalAngleFugacity φ) (actualExpCartanLogPoint (v m)) Yn VR.2.2,
      actual_split_legacy_selected_handle_same φ P.1 P.2 hκ w (v m) S VS Lab R A]
    unfold actualComplementaryGapBaseWeight actualComplementaryGapLog
    rw [dif_pos (Nat.succ_pos m)]
  rw [Eq]

#print axioms actual_complementary_gap_cp45_base_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
