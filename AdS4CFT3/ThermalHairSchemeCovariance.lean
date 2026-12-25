import AdS4CFT3.ThermalHairConstraintCore
/-!
# BF counterterm covariance, including source variations

At two admissible scales μ,ν, the two logarithms differ by the constant
η=log(ν/μ). Subtracting the *regulated* energies at finite radius leaves
the product of independent normalized scalar traces. This gives exact
scheme transport for a given bulk family and not just dimensional
reasoning. The finite scalar-potential term restores invariance precisely
when κ runs by η. This argument applies equally to nonzero and zero
background hair; uniqueness of the running law requires a nonzero source.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qBFScaleShift (μ ν : ℝ) : ℝ := Real.log (ν/μ)

lemma qBFScaleShift_cocycle {μ ν ξ : ℝ} (M : 0<μ) (N : 0<ν) (X : 0<ξ) :
    qBFScaleShift μ ξ = qBFScaleShift μ ν+qBFScaleShift ν ξ := by
  simp only [qBFScaleShift,Real.log_div M.ne' N.ne',Real.log_div N.ne' M.ne',
    Real.log_div X.ne' M.ne',Real.log_div X.ne' N.ne']
  ring

lemma qBFLog_change {μ ν r : ℝ} (M : 0<μ) (N : 0<ν) (P : 0<r) :
    qCutScaleLog ν r = qCutScaleLog μ r-qBFScaleShift μ ν := by
  simp only [qCutScaleLog,qBFScaleShift,Real.log_div P.ne' M.ne',
    Real.log_div P.ne' N.ne',Real.log_div N.ne' M.ne']
  ring

lemma qBFLog_toTop {μ : ℝ} (M : 0<μ) : Tendsto (qCutScaleLog μ) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const M)

/-- Physical β at scale ν differs by η α, including at α=0 without a
division. -/
theorem qBFTrace_change {μ ν α β : ℝ} {X : ℝ → ℝ} (M : 0<μ) (N : 0<ν)
    (B : Tendsto (fun r => X r-α*qCutScaleLog μ r) atTop (𝓝 β)) :
    Tendsto (fun r => X r-α*qCutScaleLog ν r) atTop (𝓝 (β+α*qBFScaleShift μ ν)) := by
  apply (B.add_const (α*qBFScaleShift μ ν)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r P
  rw [qBFLog_change M N P]; ring

lemma qBFTrace_normalized {μ α β : ℝ} {X : ℝ → ℝ} (M : 0<μ)
    (B : Tendsto (fun r => X r-α*qCutScaleLog μ r) atTop (𝓝 β)) :
    Tendsto (fun r => X r/qCutScaleLog μ r) atTop (𝓝 α) := by
  have T := qBFLog_toTop M
  apply (show Tendsto (fun r => (X r-α*qCutScaleLog μ r)*(qCutScaleLog μ r)⁻¹+α)
    atTop (𝓝 α) by simpa using (B.mul (tendsto_inv_atTop_zero.comp T)).add_const α).congr'
  filter_upwards [T.eventually (eventually_ne_atTop 0)] with r n
  field_simp [n];ring

/-- Exact finite-radius difference. The mass cancels identically.
The two denominators are *different*, even in the same bulk geometry. -/
lemma qBFLocal_scaleAt {μ ν r : ℝ} (c γ : ℝ) (m φ : ℝ → ℝ)
    (M : 0<μ) (N : 0<ν) (P : 0<r)
    (U : qCutScaleLog μ r ≠ 0) (V : qCutScaleLog ν r ≠ 0) :
    qBFLocalEnergy c ν γ m φ r-qBFLocalEnergy c μ γ m φ r =
      -(c*qBFScaleShift μ ν)/2 *
        (qBFScaledX φ r/qCutScaleLog μ r)*(qBFScaledX φ r/qCutScaleLog ν r) := by
  unfold qBFLocalEnergy qBFCutCoeff
  have H := qBFLog_change M N P
  field_simp [U,V]
  rw [H]; ring

/-- The canonical finite scheme shift of the renormalized mass is
−η α²/2. This limit does not require independent finiteness of the two
unsubtracted masses or a prior existence proof for the renormalized one. -/
theorem qBFRawEnergy_scale {μ ν α β : ℝ} (c γ : ℝ) (m φ : ℝ → ℝ)
    (M : 0<μ) (N : 0<ν)
    (B : Tendsto (fun r => qBFScaledX φ r-α*qCutScaleLog μ r) atTop (𝓝 β)) :
    Tendsto (fun r => qBFLocalEnergy c ν γ m φ r-qBFLocalEnergy c μ γ m φ r)
      atTop (𝓝 (-(c*qBFScaleShift μ ν)*α^2/2)) := by
  have Xm := qBFTrace_normalized M B
  have Xn := qBFTrace_normalized N (qBFTrace_change M N B)
  have K := (Xm.const_mul (-(c*qBFScaleShift μ ν)/2)).mul Xn
  convert K.congr' (show
    (fun r => -(c*qBFScaleShift μ ν)/2*(qBFScaledX φ r/qCutScaleLog μ r)*
      (qBFScaledX φ r/qCutScaleLog ν r)) =ᶠ[atTop] _ from by
    filter_upwards [eventually_gt_atTop (0:ℝ),(qBFLog_toTop M).eventually (eventually_ne_atTop 0),
      (qBFLog_toTop N).eventually (eventually_ne_atTop 0)] with r P U V
    exact (qBFLocal_scaleAt c γ m φ M N P U V).symm) using 1 <;>
    first | rfl | congr 1 <;> ring

def qBFMixedLocalEnergy (c μ γ κ α : ℝ) (m φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  qBFLocalEnergy c μ γ m φ r + κ*α^2/2

theorem qBFMixed_scale_difference {μ ν α β : ℝ} (c γ κ κ' : ℝ) (m φ : ℝ → ℝ)
    (M : 0<μ) (N : 0<ν)
    (B : Tendsto (fun r => qBFScaledX φ r-α*qCutScaleLog μ r) atTop (𝓝 β)) :
    Tendsto (fun r => qBFMixedLocalEnergy c ν γ κ' α m φ r-
      qBFMixedLocalEnergy c μ γ κ α m φ r) atTop
      (𝓝 ((κ'-κ-c*qBFScaleShift μ ν)*α^2/2)) := by
  have J := (qBFRawEnergy_scale c γ m φ M N B).add_const ((κ'-κ)*α^2/2)
  convert J.congr' (show (fun r => qBFLocalEnergy c ν γ m φ r-
    qBFLocalEnergy c μ γ m φ r+(κ'-κ)*α^2/2) =ᶠ[atTop]
      (fun r => qBFMixedLocalEnergy c ν γ κ' α m φ r-
        qBFMixedLocalEnergy c μ γ κ α m φ r) from
    Eventually.of_forall (fun r => by unfold qBFMixedLocalEnergy; ring)) using 1 <;>
    first | rfl | congr 1 <;> ring

/-- If μ is known to have a finite renormalized mixed energy, then the
same bulk configuration at ν has exactly the same limit once κ is run.
No new subtraction constant can be chosen at the second scale. -/
theorem qBFMixed_scale_invariant {μ ν γ κ α β E : ℝ} {m φ : ℝ → ℝ}
    (M : 0<μ) (N : 0<ν)
    (B : Tendsto (fun r => qBFScaledX φ r-α*qCutScaleLog μ r) atTop (𝓝 β))
    (H : Tendsto (qBFMixedLocalEnergy 1 μ γ κ α m φ) atTop (𝓝 E)) :
    Tendsto (qBFMixedLocalEnergy 1 ν γ (κ+qBFScaleShift μ ν) α m φ) atTop (𝓝 E) := by
  have D := qBFMixed_scale_difference 1 γ κ (κ+qBFScaleShift μ ν) m φ M N B
  have Z : (κ+qBFScaleShift μ ν-κ-1*qBFScaleShift μ ν)*α^2/2 = 0 := by ring
  rw [Z] at D
  simpa only [sub_add_cancel,zero_add] using D.add H

/-- For a nonzero physical source, requiring scheme-independent finite
mixed energy forces exactly the same running of κ as requiring β=κα
to remain the boundary condition on the fixed bulk field. -/
theorem qBFMixed_invariant_iff_running {μ ν γ κ κ' α β : ℝ} {m φ : ℝ → ℝ}
    (M : 0<μ) (N : 0<ν) (A : α≠0)
    (B : Tendsto (fun r => qBFScaledX φ r-α*qCutScaleLog μ r) atTop (𝓝 β)) :
    Tendsto (fun r => qBFMixedLocalEnergy 1 ν γ κ' α m φ r-
      qBFMixedLocalEnergy 1 μ γ κ α m φ r) atTop (𝓝 0) ↔ κ'=κ+qBFScaleShift μ ν := by
  have D := qBFMixed_scale_difference 1 γ κ κ' m φ M N B
  constructor
  · intro H; have E := tendsto_nhds_unique D H
    have J : (κ'-κ-1*qBFScaleShift μ ν)*α^2=0 := by linarith
    have V := (mul_eq_zero.mp J).resolve_right (pow_ne_zero 2 A)
    linarith
  · intro H
    have J : (κ'-κ-1*qBFScaleShift μ ν)*α^2/2=0 := by rw [H]; ring
    rwa [J] at D

/-- Wrong c produces an actual logarithmic divergence of the energy if
the coefficient-one cutoff has a finite limit and α≠0. This is stronger
than observing an incorrect radial derivative. -/
theorem qBFMistuned_leading_log {μ γ α β E : ℝ} (c : ℝ) {m φ : ℝ → ℝ}
    (M : 0<μ) (B : Tendsto (fun r => qBFScaledX φ r-α*qCutScaleLog μ r) atTop (𝓝 β))
    (H : Tendsto (qBFLocalEnergy 1 μ γ m φ) atTop (𝓝 E)) :
    Tendsto (fun r => qBFLocalEnergy c μ γ m φ r/qCutScaleLog μ r)
      atTop (𝓝 ((1-c)*α^2/2)) := by
  have T := qBFLog_toTop M
  have J := (H.mul (tendsto_inv_atTop_zero.comp T)).add
    (((qBFTrace_normalized M B).pow 2).const_mul ((1-c)/2))
  have K : E*0+((1-c)/2)*α^2=(1-c)*α^2/2 := by ring
  rw [K] at J
  apply J.congr'
  filter_upwards [T.eventually (eventually_ne_atTop 0)] with r L
  simp only [Function.comp_apply]
  unfold qBFLocalEnergy qBFCutCoeff
  field_simp [L]; ring

#print axioms qBFMixed_scale_invariant
#print axioms qBFMixed_invariant_iff_running
#print axioms qBFMistuned_leading_log
end
end AdS4CFT3.Scalar.Thermal
