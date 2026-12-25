import AdS4CFT3.HydroSpectralGlobalRNLateTime

/-!
# Moving observations: sound phase and independent damping scale

For actual equilibrium signals, q²|t| sets the attenuation while cqt
sets the sound oscillation. The two variables remain distinct even if
the observation time changes at each momentum. No differentiability of
the hydrodynamic approximation is needed or asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem moving_time_error {a ν c : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (cp : 0<c) (cs : c^2=1/2)
    (u v : Source) {q : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) (t : ℕ → ℝ) :
    Tendsto (fun n=>kernelTime ha ν u v (q n) (t n)-timeEnvelope a ν c u v (q n) (t n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε ep
  obtain ⟨δ,dp,b⟩:=uniform_time_signal ap ha vn cp cs u v ε ep
  filter_upwards [qz.eventually_lt_const dp] with n h
  simpa [Real.dist_eq,kernelTime] using b (q n) (qp n) h (t n)

/-- All coherent sound and heat relaxation curves along moving
observation clocks, including a nonzero residual diffusion envelope
with an independently specified limiting acoustic phase. -/
theorem coherent_clock {a ν c τ L : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (cp : 0<c) (cs : c^2=1/2)
    (u v : Source) {q t : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0))
    (damping : Tendsto (fun n=>(q n)^2*|t n|) atTop (𝓝 τ))
    (phase : Tendsto (fun n=>Real.cos (c*q n*t n)) atTop (𝓝 L)) :
    Tendsto (fun n=>kernelTime ha ν u v (q n) (t n)) atTop
      (𝓝 (Real.pi*(centralVertex a u v/RN.diffWidth a)*Real.exp (-(RN.diffWidth a)*τ)+
        2*Real.pi*acousticResidue a ν u v*Real.exp (-(RN.soundWidth a)*τ)*L)) := by
  have D:=(Real.continuous_exp.continuousAt.tendsto.comp (damping.const_mul (-RN.diffWidth a))).const_mul (Real.pi*(centralVertex a u v/RN.diffWidth a))
  have G:=(Real.continuous_exp.continuousAt.tendsto.comp (damping.const_mul (-RN.soundWidth a))).const_mul (2*Real.pi*acousticResidue a ν u v)
  have b:=(moving_time_error ap ha vn cp cs u v qp qz t).add (D.add (G.mul phase))
  simpa only [timeEnvelope,Function.comp_def,zero_add,sub_add_cancel] using b

/-- On the ballistic clock the heat mode is still static; the sound
mode acts as an undamped oscillator with nontrivial phase. -/
theorem ballistic_clock {a ν c τ : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (cp : 0<c) (cs : c^2=1/2)
    (u v : Source) {q t : ℕ → ℝ} (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0))
    (travel : Tendsto (fun n=>q n*t n) atTop (𝓝 τ)) :
    Tendsto (fun n=>kernelTime ha ν u v (q n) (t n)) atTop
      (𝓝 (Real.pi*(centralVertex a u v/RN.diffWidth a)+
        2*Real.pi*acousticResidue a ν u v*Real.cos (c*τ))) := by
  have b:=qz.mul travel.abs
  simp only [zero_mul] at b
  have d:Tendsto (fun n=>(q n)^2*|t n|) atTop (𝓝 0) := by
    apply b.congr; intro n; rw [abs_mul,abs_of_pos (qp n)]; ring
  have p:Tendsto (fun n=>Real.cos (c*q n*t n)) atTop (𝓝 (Real.cos (c*τ))) := by
    simpa only [Function.comp_def,mul_assoc] using Real.continuous_cos.continuousAt.tendsto.comp (travel.const_mul c)
  simpa using coherent_clock ap ha vn cp cs u v qp qz d p

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
