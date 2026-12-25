import AdS4CFT3.HydroElectricRNDyonicTensorUniqueInfall
import AdS4CFT3.HydroElectricRNDyonicTensorFluxAbsorption
/-!
# Source-free shear and strict absorption on the real frequency axis

A real nonzero frequency lies on the boundary of the causal half-plane;
strict coercivity there cannot be deduced by continuity from the open
half-plane. The exact conserved energy flux first forces the horizon
strain to zero for zero UV source. The horizon-degenerate uniqueness
estimate then kills the entire exterior wave. Conversely every actual
response to a nonzero strain has strictly positive dissipation. A
divergent real local counterterm may be used: only the subtracted
momentum must have a finite UV limit.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open Polarizations

theorem vanishing_at_tip {h n b:ℝ} {H:ℝ→ℂ} (hp:0<h) {ω:ℝ} (w:ω≠0)
    (S:shell h n b (axis ω) H) (I:ingoing h H) (C:ℝ→ℝ) (J:ℂ)
    (UV:Tendsto H atTop (𝓝 0)) (F:Tendsto (cut h n b ω C H) atTop (𝓝 J)):
    H h=0:=by
  have A:=spectral_identity hp w S I C 0 J UV F
  have N:h^2*normSq (H h)=0:=A.symm.trans (by simp [wedge])
  exact normSq_eq_zero.mp ((mul_eq_zero.mp N).resolve_left (pow_ne_zero 2 hp.ne'))

theorem no_real_mode {h n b:ℝ} {H:ℝ→ℂ} (hp:0<h) (T:0<temperature h n b)
    {ω:ℝ} (w:ω≠0) (S:shell h n b (axis ω) H) (I:ingoing h H) (C:ℝ→ℝ) (J:ℂ)
    (UV:Tendsto H atTop (𝓝 0)) (F:Tendsto (cut h n b ω C H) atTop (𝓝 J)):
    ∀r:ℝ,h<r→H r=0 ∧deriv H r=0:=
  zero_infall hp T (by simp [axis]) S I (vanishing_at_tip hp w S I C J UV F)

lemma source_from_tip {h n b:ℝ} {H:ℝ→ℂ} (hp:0<h) (T:0<temperature h n b)
    {ω:ℝ} (S:shell h n b (axis ω) H) (I:ingoing h H) {src:ℂ}
    (UV:Tendsto H atTop (𝓝 src)) (non:src≠0):H h≠0:=by
  intro tip
  have z:=zero_infall hp T (by simp [axis]) S I tip
  have E:∀ᶠr in (atTop:Filter ℝ),(0:ℂ)=H r:=by
    filter_upwards [eventually_gt_atTop h] with r hr using (z r hr).1.symm
  exact non (tendsto_nhds_unique UV (tendsto_const_nhds.congr' E))

theorem strict_absorption {h n b:ℝ} {H:ℝ→ℂ} (hp:0<h) (T:0<temperature h n b)
    {ω:ℝ} (w:ω≠0) (S:shell h n b (axis ω) H) (I:ingoing h H) (C:ℝ→ℝ) (J src:ℂ)
    (UV:Tendsto H atTop (𝓝 src)) (F:Tendsto (cut h n b ω C H) atTop (𝓝 J))
    (non:src≠0):0< -wedge src J/ω:=
  (measured_positive hp w S I C src J UV F).mpr (source_from_tip hp T S I UV non)

/-- The assertion rules out a real eigenmode inside the *measured*
finite-renormalized-flux class. No finiteness condition is silently
imposed on all formal Frobenius solutions of the differential expression. -/
theorem no_measured_eigenfunction {h n b:ℝ} (hp:0<h) (T:0<temperature h n b)
    {ω:ℝ} (w:ω≠0) (C:ℝ→ℝ):
    ¬∃(H:ℝ→ℂ) (J:ℂ),ingoing h H ∧shell h n b (axis ω) H ∧Tendsto H atTop (𝓝 0) ∧
      Tendsto (cut h n b ω C H) atTop (𝓝 J) ∧∃r:ℝ,h<r ∧H r≠0:=by
  rintro ⟨H,J,I,S,UV,F,r,hr,non⟩;exact non ((no_real_mode hp T w S I C J UV F r hr).1)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
