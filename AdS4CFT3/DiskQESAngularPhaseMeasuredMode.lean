import AdS4CFT3.DiskQESAngularZeroModeProjection

/-!
# Physical measured energy of an arbitrary phase of a Green mode

The actual cosine-mode response has finite measured energy by
its proper Green endpoint contract. Matching that mode with
itself and applying Fubini gives integrability of the full
radial energy envelope, with the correct factor for mode zero.
Every phase-shifted mode has energy bounded by this same
envelope, using independent sine and cosine bounds. This
works for genuinely noncompact generated sources, whose
energy need not have a uniform pointwise bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def phaseModeR (q : ℕ) (α : ℝ) (u : ℝ→ℝ) (x : ℝ×ℝ) :=
  deriv u x.1*cos ((q:ℝ)*x.2+α)
def phaseModeA (q : ℕ) (α : ℝ) (u : ℝ→ℝ) (x : ℝ×ℝ) :=
  -(q:ℝ)*u x.1*sin ((q:ℝ)*x.2+α)

theorem physical_mode_radial_energy_integrable {q : ℕ} {f u : ℝ→ℝ} (S : MixedPhysicalModeResponse q f u):
    IntervalIntegrable (modeWeakPair q u u) volume 0 1 := by
  have M:=physical_modal_cross_integrable S S
  by_cases E:q=0
  · subst q;exact zero_modal_cross_integrable u u M
  · exact mode_weak_pair_integrable (Nat.pos_of_ne_zero E) u u M

theorem phase_mode_measurable {q : ℕ} {f u : ℝ→ℝ} (S : MixedPhysicalModeResponse q f u) (α : ℝ):
    Measurable (phaseModeR q α u) ∧ Measurable (phaseModeA q α u) := by
  have A:=measurable_deriv u
  have B:=S.heightMeasured
  constructor
  · unfold phaseModeR;fun_prop
  · unfold phaseModeA;fun_prop

theorem phase_mode_quad_bound (q : ℕ) (α : ℝ) (u : ℝ→ℝ) {x : ℝ×ℝ}
    (X : x.1∈Ioo (0:ℝ) 1):
    0≤fullQuad (phaseModeR q α u) (phaseModeA q α u) x ∧
      fullQuad (phaseModeR q α u) (phaseModeA q α u) x≤modeWeakPair q u u x.1/2 := by
  have P:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  have C:cos ((q:ℝ)*x.2+α)^2≤1:=by nlinarith only [sin_sq_add_cos_sq ((q:ℝ)*x.2+α),sq_nonneg (sin ((q:ℝ)*x.2+α))]
  have S:sin ((q:ℝ)*x.2+α)^2≤1:=by nlinarith only [sin_sq_add_cos_sq ((q:ℝ)*x.2+α),sq_nonneg (cos ((q:ℝ)*x.2+α))]
  have A:=mul_le_mul_of_nonneg_left C (show 0≤radialWeight x.1*(deriv u x.1)^2 by positivity)
  have B:=mul_le_mul_of_nonneg_left S (show 0≤(q:ℝ)^2*angularWeight x.1*(u x.1)^2 by positivity)
  refine ⟨quadratic_nonneg (Ioo_subset_Icc_self X) _ _,?_⟩
  unfold fullQuad quadratic phaseModeR phaseModeA modeWeakPair
  nlinarith only [A,B]

theorem phase_mode_measured_energy {q : ℕ} {f u : ℝ→ℝ} (S : MixedPhysicalModeResponse q f u) (α : ℝ):
    Integrable (fullQuad (phaseModeR q α u) (phaseModeA q α u)) diskMeasure := by
  have H:=physical_mode_radial_energy_integrable S
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at H
  have I:Integrable (fun x:ℝ×ℝ=>modeWeakPair q u u x.1/2) diskMeasure:=by
    unfold diskMeasure
    exact (H.comp_fst (volume.restrict (Ioc (0:ℝ) (2*π)))).div_const 2
  obtain ⟨A,B⟩:=phase_mode_measurable S α
  have P:Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight AnnularRT.ang;fun_prop
  have W:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight AnnularRT.ang;fun_prop
  have M:Measurable (fullQuad (phaseModeR q α u) (phaseModeA q α u)):=by unfold fullQuad quadratic;fun_prop
  apply I.mono' M.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  obtain ⟨L,U⟩:=phase_mode_quad_bound q α u X
  rw [Real.norm_of_nonneg L];exact U

#print axioms physical_mode_radial_energy_integrable
#print axioms phase_mode_measured_energy
end AdS4CFT3.DiskQES.Angular
