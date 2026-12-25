import AdS4CFT3.ThermalHairNullEnergyEstimate

/-!
# Driven double-trace boundary coupling and the time-dependent work law

A double-trace quench K(v) is not an innocuous substitution of K for a
constant in the passive energy formula. Changing the stored boundary
term by (K−κ)α²/2 gives the extra work K'α²/2 even when the mixed source
Kα−β vanishes. The chosen constant reference ensemble cancels exactly
from the final law. No QFT evolution beyond the specified mixed boundary
condition is needed.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {R μ κ t0 t1 : ℝ} {D F U f : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} {z : QBFTrace}
variable {α β dα dβ d p K dK : ℝ→ℝ}

def qCharEndShift (κ : ℝ) (K α : ℝ→ℝ) (t : ℝ) := (K t-κ)*(α t)^2/2
def qCharEndPower (κ : ℝ) (K dK α dα : ℝ→ℝ) (t : ℝ) := dK t*(α t)^2/2+(K t-κ)*α t*dα t
def qCharQuenchWork (t0 t1 : ℝ) (K dK α β dα : ℝ→ℝ) :=
  ∫t in t0..t1,(K t*α t-β t)*dα t+dK t*(α t)^2/2

lemma qChar_end_shift_jet {t : ℝ} (A : HasDerivAt α (dα t) t) (C : HasDerivAt K (dK t) t) :
    HasDerivAt (qCharEndShift κ K α) (qCharEndPower κ K dK α dα t) t := by
  apply (((C.sub_const κ).fun_mul (A.fun_pow 2)).div_const 2).congr_deriv
  unfold qCharEndPower; ring

lemma qChar_quench_decompose (A : ∀ t,HasDerivAt α (dα t) t) (C : ∀ t,HasDerivAt K (dK t) t)
    (Ad : Continuous dα) (Cd : Continuous dK) (BC : Continuous β) :
    qCharQuenchWork t0 t1 K dK α β dα=qCharExternalWork κ t0 t1 α β dα+
      (qCharEndShift κ K α t1-qCharEndShift κ K α t0) := by
  have a:Continuous α:=continuous_iff_continuousAt.mpr (fun t=>(A t).continuousAt)
  have k:Continuous K:=continuous_iff_continuousAt.mpr (fun t=>(C t).continuousAt)
  have E:Continuous (qCharEndPower κ K dK α dα):=by unfold qCharEndPower; fun_prop
  have b:Continuous (fun t=>(κ*α t-β t)*dα t):=by fun_prop
  have next:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>qChar_end_shift_jet (κ:=κ) (A t) (C t)) (E.intervalIntegrable (μ:=volume) t0 t1)
  unfold qCharQuenchWork qCharExternalWork
  rw [←next,←intervalIntegral.integral_add (b.intervalIntegrable _ _) (E.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _; unfold qCharEndPower; ring

lemma qChar_slice_shift (μ κ : ℝ) (D F U : ℝ→ℝ) (H : ℝ→ℝ→ℝ) (α K : ℝ→ℝ) (t : ℝ) (c : ℝ×ℝ) :
    qCharSliceEnergy μ (K t) D F U H α t c=qCharSliceEnergy μ κ D F U H α t c+qCharEndShift κ K α t := by
  unfold qCharSliceEnergy qBFRadialForm qCharEndShift; ring

lemma qChar_initial_reference {E : ℝ} (t : ℝ)
    (H0 : Tendsto (qCharSliceEnergy μ (K t) D F U H α t) (qBFPhysicalExhaustion R) (𝓝 E)) :
    Tendsto (qCharSliceEnergy μ κ D F U H α t) (qBFPhysicalExhaustion R) (𝓝 (E-qCharEndShift κ K α t)) := by
  apply (H0.sub_const _).congr'; filter_upwards with c; rw [qChar_slice_shift μ κ,add_sub_cancel_right]

lemma qChar_final_reference {E : ℝ} (t : ℝ)
    (H1 : Tendsto (qCharSliceEnergy μ κ D F U H α t) (qBFPhysicalExhaustion R) (𝓝 E)) :
    Tendsto (qCharSliceEnergy μ (K t) D F U H α t) (qBFPhysicalExhaustion R) (𝓝 (E+qCharEndShift κ K α t)) := by
  apply (H1.add_const _).congr'; filter_upwards with c; exact (qChar_slice_shift μ κ D F U H α K t c).symm

variable (A : QBFStabilityReference R μ D F U f z) (N : QArealOpticalEnd R D F)
variable (Y : QCharEvolution R μ κ t0 t1 D F U H V α β dα dβ d p)
variable (T : t0≤t1) (C : ∀ t,HasDerivAt K (dK t) t) (Cd : Continuous dK) (BC : Continuous β)
variable {E0 : ℝ} (E : Tendsto (qCharSliceEnergy μ (K t0) D F U H α t0) (qBFPhysicalExhaustion R) (𝓝 E0))

include A N Y T C Cd BC E in
theorem qChar_quenched_renormalized_energy :
    Tendsto (qCharSliceEnergy μ (K t1) D F U H α t1) (qBFPhysicalExhaustion R)
      (𝓝 (E0+qCharQuenchWork t0 t1 K dK α β dα-qCharHeatLoss R t0 t1 d)) := by
  have L:=qChar_renormalized_evolution A N Y.wave Y.slab Y.traces Y.domination T (qChar_initial_reference t0 E)
  have F:=qChar_final_reference (K:=K) t1 L
  have W:=qChar_quench_decompose (κ:=κ) (t0:=t0) (t1:=t1) Y.traces.source C Y.traces.sourceVelocity Cd BC
  convert F using 2
  unfold qCharHeatLoss qCharExternalWork at *; linarith only [W]

include A N Y T C Cd BC E in
theorem qChar_quenched_boundary_cost (F1 : QBFQuadraticTrial R μ (H t1) (α t1) (β t1)) :
    (K t1-z.response/z.source)*(α t1)^2/2+qCharHeatLoss R t0 t1 d≤E0+qCharQuenchWork t0 t1 K dK α β dα := by
  have L:=qChar_quenched_renormalized_energy A N Y T C Cd BC E
  have P:=bf_sharp_robin_lower_bound A F1 tendsto_fst tendsto_snd (qChar_undouble L)
  linarith only [P]

lemma qChar_quench_without_source (T : t0≤t1) (off : ∀ t∈Icc t0 t1,β t=K t*α t) :
    qCharQuenchWork t0 t1 K dK α β dα=∫t in t0..t1,dK t*(α t)^2/2 := by
  apply intervalIntegral.integral_congr
  intro t h; rw [uIcc_of_le T] at h; simp [off t h]

include A N Y T C Cd BC E in
theorem qChar_softened_boundary (F1 : QBFQuadraticTrial R μ (H t1) (α t1) (β t1))
    (positive : z.response/z.source≤K t1) (off : ∀ t∈Icc t0 t1,β t=K t*α t) (soft : ∀ t∈Icc t0 t1,dK t≤0) :
    qCharHeatLoss R t0 t1 d≤E0 ∧ (K t1-z.response/z.source)*(α t1)^2/2≤E0-qCharHeatLoss R t0 t1 d := by
  have B:=qChar_quenched_boundary_cost A N Y T C Cd BC E F1
  rw [qChar_quench_without_source T off] at B
  have H:(∫t in t0..t1,dK t*(α t)^2/2)≤0:=by
    have J:=intervalIntegral.integral_nonneg (μ:=volume) (f:=fun t=> -(dK t*(α t)^2/2)) T
      (fun _ ht=>neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (soft _ ht) (sq_nonneg _)) (by norm_num)))
    simpa only [intervalIntegral.integral_neg,neg_nonneg] using J
  have p:=mul_nonneg (sub_nonneg.mpr positive) (sq_nonneg (α t1))
  exact ⟨by linarith only [B,H,p],by linarith only [B,H]⟩

#print axioms qChar_quenched_renormalized_energy
#print axioms qChar_softened_boundary
end
end AdS4CFT3.Scalar.Thermal
