import AdS4CFT3.TwistedFlavorSelectedMassIdentity
import AdS4CFT3.TwistedFlavorHandleRoundComparison
/-! # Exact leading coefficient of the true four-flavor ABJM selected handle
Fixed positive integer Chern--Simons level; both doublets genuinely
split and chemical mean anywhere in the allowed open physical chamber.
This is the original finite-rank genus-three localization summand,
not the evaluation of a continuum functional by itself. No spacing,
concentration, UV-cutoff, finite-band, or microscopic replacement
hypothesis remains. No assertion about competing Bethe summands.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem selected_row_defect_vanishes {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>signedRowDefect p η k (w n)) atTop (𝓝 0) := by
  let D:=sortedD p η;let C:=predictedHandleCoefficient D k
  let A:=fun n=>(∑i,observedDiskRow p k (w n) i)/(n:ℝ)
  let L:=fun n=>(∑i,linearizedRow p k (w n) i)/(n:ℝ)
  have mu:=selected_bulk_sum_rule h (show 0<(k:ℝ) by exact_mod_cast hk)
  have left:=true_selected_work_limit hk h w S
  have right:=genuine_full_selected_disk hk ha hb h w S
  have line:Tendsto L atTop (𝓝 C):=by
    have Z:=left.add right;rw [mu] at Z
    exact Z.congr (fun n=>(selected_finite_row_identity k p (w n)).symm)
  have sn:Tendsto (fun n:ℕ=>Real.sqrt (n:ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have err:Tendsto (fun n=>A n-L n) atTop (𝓝 0):=by
    have small:Tendsto (fun n:ℕ=>(2:ℝ)/sqrt n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop sn
    apply squeeze_zero' _ _ small
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simpa only [A,L,←sub_div] using (true_selector_mean_budget hk hn (S n)).1
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simpa only [A,L,←sub_div] using (true_selector_mean_budget hk hn (S n)).2
  have mean:Tendsto A atTop (𝓝 C):=by simpa only [sub_add_cancel,zero_add] using err.add line
  have one:=genuine_unclipped_handle_sampler hk ha hb h w S
  have both:=mean.sub one
  change Tendsto _ atTop (𝓝 (C-C)) at both
  rw [sub_self] at both
  apply both.congr;intro n;unfold signedRowDefect A empirical;rw [sum_sub_distrib,sub_div]

/-- The original selected microscopic coefficient at arbitrary fixed level
and all strictly split independent four-potentials in the positive chamber. -/
theorem exact_original_selected_handle {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>Real.log ‖physicalHandle k p η (w n)‖/sizeScale n)
      atTop (𝓝 (predictedHandleCoefficient (sortedD p η) k)) :=
  (original_coefficient_iff_local_rows hk ha hb h w S).mpr (selected_row_defect_vanishes hk ha hb h w S)

/-- No existence assumption or choice of a microscopic approximating sequence
is required. The original unique finite-rank physical Bethe vacuum exists. -/
theorem canonical_split_handle {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) :
    Tendsto (fun n=>Real.log ‖physicalHandle k p η (chosen n hk p η)‖/sizeScale n)
      atTop (𝓝 (predictedHandleCoefficient (sortedD p η) k)) :=
  exact_original_selected_handle hk ha hb h _ (fun n=>chosen_state n hk h)

/-- Independent physical normalization by the *original* reduced ABJM
round-sphere partition function, with no remaining local-row hypothesis. -/
theorem genuine_selected_handle_over_round {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η)
    (w:∀n,Point n) (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n:ℕ=>Real.log ‖physicalHandle k p η (w n)‖/
      (-Real.log (QuantumGas.reducedPartition k n))) atTop (𝓝 (normalizedHandleShape (sortedD p η))) :=
  genuine_handle_over_round_of_rows hk ha hb h w S (selected_row_defect_vanishes hk ha hb h w S)

#print axioms exact_original_selected_handle
#print axioms canonical_split_handle
#print axioms genuine_selected_handle_over_round
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
