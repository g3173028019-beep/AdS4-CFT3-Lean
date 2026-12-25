import AdS4CFT3.ThermalHairCycleDissipation

/-!
# Strict absorption for a bright, recurrent time-domain signal

A returning exterior profile with no net boundary work has vanishing
horizon velocity throughout the entire time window, including its
endpoints. Conversely a nonzero regular horizon velocity at any time
forces strictly positive work. This is not a spectral completeness or
a no-breather assertion: a general dark interior disturbance is not
ruled out by the boundary energy statement alone.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

lemma qChar_loss_strict_iff {R t0 t1 : ℝ} {d : ℝ→ℝ} (r : 0<R) (T : t0<t1) (C : Continuous d) :
    0<qCharHeatLoss R t0 t1 d ↔ ∃ t∈Icc t0 t1,d t≠0 := by
  constructor
  · intro pos
    by_contra! H
    have eq:qCharHeatLoss R t0 t1 d=∫ _ in t0..t1,(0:ℝ):=by
      apply intervalIntegral.integral_congr; intro t p; rw [uIcc_of_le T.le] at p
      simp [H t p]
    simp [eq] at pos
  · rintro ⟨t,ht,live⟩
    have c:Continuous (fun t=>R^2*(d t)^2):=(C.pow 2).const_mul _
    exact intervalIntegral.integral_pos T c.continuousOn (fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨t,ht,mul_pos (sq_pos_of_pos r) (sq_pos_of_ne_zero live)⟩

theorem qChar_recurrent_undriven_dark {R μ κ t0 t1 E0 : ℝ} {D F U f : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} {z : QBFTrace}
    {α β dα dβ d p : ℝ→ℝ} (A : QBFStabilityReference R μ D F U f z) (N : QArealOpticalEnd R D F)
    (Y : QCharEvolution R μ κ t0 t1 D F U H V α β dα dβ d p) (T : t0<t1) (C : Continuous d)
    (E : Tendsto (qCharSliceEnergy μ κ D F U H α t0) (qBFPhysicalExhaustion R) (𝓝 E0))
    (profile : ∀ r,R<r → H t1 r=H t0 r) (cycle : α t1=α t0) (off : ∀ t∈Icc t0 t1,β t=κ*α t) :
    ∀ t∈Icc t0 t1,d t=0 := by
  have W:=qChar_recurrent_absorption A N Y T.le E profile cycle
  rw [qChar_external_source_off off T.le] at W
  intro t p; by_contra n
  have positive:=(qChar_loss_strict_iff N.radius T C).mpr ⟨t,p,n⟩
  linarith only [W,positive]

#print axioms qChar_recurrent_undriven_dark
end
end AdS4CFT3.Scalar.Thermal
