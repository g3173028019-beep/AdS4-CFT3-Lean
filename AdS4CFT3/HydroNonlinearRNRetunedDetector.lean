import AdS4CFT3.HydroNonlinearRNStaticTensor
import AdS4CFT3.HydroSpectralGlobalRNExperiment

/-!
# Measuring the CFT static cubic tensor by retuning the physical horizon

Two *different equilibrium states* are compared after each has been
measured with a finite-band two-point apparatus. This is an integrated
zero-mode, thermodynamic three-insertion measurement. It neither asserts
a three-frequency KMS theorem nor equates it with a finite-frequency
bulk three-graviton Witten diagram.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN

/-- Everything inside this function is prescribed at a single
background and at one finite spatial wave number. -/
def reading (β α Ω : ℝ) (u v : Source) (q : ℝ) : ℝ :=
  let Q:=chartCharge α; let r:=chartRadius β α; let ν:=Grand.electricUnit Q r
  let F:=fun w:Source=>GlobalRN.noise (admissible_chart α) ν β (forceSource w) (forceSource w)
  r*RN.horizonTemp Q r*β*
    (irWeight Ω (F (u+v)) q/(2*Real.pi)-irWeight Ω (F (u-v)) q/(2*Real.pi))/4

theorem charge_positive {α : ℝ} (ap : 0<α) : 0<chartCharge α :=
  div_pos ap (mul_pos (by norm_num) (radius_positive α))

theorem calibrated_reading {β α Ω c : ℝ} (bp : 0<β) (ap : 0<α) (Ωp : 0<Ω)
    (cp : 0<c) (cs : c^2=1/2) (u v : Source) {q : ℕ → ℝ} (qp : ∀n,0<q n)
    (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n=>reading β α Ω u v (q n)) atTop (𝓝 (hessianValue β α u v)) := by
  have H:=global_detector_hessian (charge_positive ap) (div_pos (radius_positive α) bp)
    (admissible_chart α) bp Ωp cp cs u v qp qz
  rw [←physical_hessian bp α u v]; exact H

def retuned (β α Ω : ℝ) (u v w : Source) (s q : ℝ) :=
  (reading (thermalKick β w s) (electricKick α w s) Ω u v q-reading β α Ω u v q)/s

def staticSecant (β α : ℝ) (u v w : Source) (s : ℝ) :=
  (hessianValue (thermalKick β w s) (electricKick α w s) u v-hessianValue β α u v)/s

theorem kicks_admissible {β α : ℝ} (bp : 0<β) (ap : 0<α) (w : Source) :
    ∀ᶠ s in 𝓝 (0:ℝ),0<thermalKick β w s ∧ 0<electricKick α w s := by
  have B:Continuous (thermalKick β w) := by unfold thermalKick; fun_prop
  have A:Continuous (electricKick α w) := by unfold electricKick; fun_prop
  exact ((B.continuousAt.tendsto).eventually_const_lt (by simpa [thermalKick] using bp)).and
    ((A.continuousAt.tendsto).eventually_const_lt (by simpa [electricKick] using ap))

theorem fixed_kick_measurement {β α Ω c s : ℝ} (bp : 0<β) (ap : 0<α) (Ωp : 0<Ω)
    (cp : 0<c) (cs : c^2=1/2) (u v w : Source)
    (b : 0<thermalKick β w s) (a : 0<electricKick α w s) {q : ℕ → ℝ} (qp : ∀n,0<q n)
    (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n=>retuned β α Ω u v w s (q n)) atTop (𝓝 (staticSecant β α u v w s)) :=
  ((calibrated_reading b a Ωp cp cs u v qp qz).sub
    (calibrated_reading bp ap Ωp cp cs u v qp qz)).div_const s

theorem zero_kick_limit {β : ℝ} (bp : 0<β) (α : ℝ) (u v w : Source) :
    Tendsto (staticSecant β α u v w) (𝓝[≠] (0:ℝ)) (𝓝 (cubicValue β α u v w)) := by
  obtain h:=hasDerivAt_iff_tendsto_slope.mp (cubic_from_kick (α:=α) bp u v w)
  apply h.congr; intro s; simp [staticSecant,slope_def_field,thermalKick,electricKick]

/-- The observed nonlinear tensor is available as an iterated limit
with finite positive bandwidth held fixed throughout. -/
theorem measured_cubic {β α Ω c : ℝ} (bp : 0<β) (ap : 0<α) (Ωp : 0<Ω)
    (cp : 0<c) (cs : c^2=1/2) (u v w : Source) {q : ℕ → ℝ} (qp : ∀n,0<q n)
    (qz : Tendsto q atTop (𝓝 0)) :
    (∀ᶠ s in 𝓝 (0:ℝ), Tendsto (fun n=>retuned β α Ω u v w s (q n)) atTop
      (𝓝 (staticSecant β α u v w s))) ∧
    Tendsto (staticSecant β α u v w) (𝓝[≠] (0:ℝ)) (𝓝 (cubicValue β α u v w)) := by
  refine ⟨?_,zero_kick_limit bp α u v w⟩
  filter_upwards [kicks_admissible bp ap w] with s h
  exact fixed_kick_measurement bp ap Ωp cp cs u v w h.1 h.2 qp qz

/-- For any nonzero bias steps tending to zero, the measurement can
instead be done on a single diagonal sequence of finite momenta.
No unproved uniform convergence under differentiation is being used. -/
theorem diagonal_cubic {β α Ω c : ℝ} (bp : 0<β) (ap : 0<α) (Ωp : 0<Ω)
    (cp : 0<c) (cs : c^2=1/2) (u v w : Source) {q s : ℕ → ℝ} (qp : ∀n,0<q n)
    (qz : Tendsto q atTop (𝓝 0)) (sz : Tendsto s atTop (𝓝[≠] (0:ℝ))) :
    ∃N:ℕ → ℕ, (∀n,n≤N n) ∧ Tendsto (q ∘ N) atTop (𝓝 0) ∧
      Tendsto (fun n=>retuned β α Ω u v w (s n) (q (N n))) atTop (𝓝 (cubicValue β α u v w)) := by
  let B:=fun n=>staticSecant β α u v w (s n)
  let X:=fun i n=>retuned β α Ω u v w (s i) (q n)
  have h:∀ᶠ i in atTop,Tendsto (X i) atTop (𝓝 (B i)) :=
    (sz.mono_right nhdsWithin_le_nhds).eventually (measured_cubic bp ap Ωp cp cs u v w qp qz).1
  let tol:=fun n:ℕ=>1/((n:ℝ)+1)
  have small:∀n,0<tol n := by intro n; unfold tol; positivity
  have tz:Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pick (i:ℕ) : ∃n,i≤n ∧ (Tendsto (X i) atTop (𝓝 (B i)) → dist (X i n) (B i)<tol i) := by
    by_cases good:Tendsto (X i) atTop (𝓝 (B i))
    · obtain ⟨k,ik,d⟩:=((eventually_ge_atTop i).and (Metric.tendsto_nhds.mp good _ (small i))).exists
      exact ⟨k,ik,fun _=>d⟩
    · exact ⟨i,le_rfl,fun h=>(good h).elim⟩
  choose N ge M using pick
  have nt:Tendsto N atTop atTop := tendsto_atTop_mono ge tendsto_id
  have d:Tendsto (fun n=>dist (X n (N n)) (B n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg))
      (h.mono fun i hi=>(M i hi).le) tz
  have b:Tendsto B atTop (𝓝 (cubicValue β α u v w)) := (zero_kick_limit bp α u v w).comp sz
  exact ⟨N,ge,qz.comp nt,(b.congr_dist (by simpa only [dist_comm] using d))⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
