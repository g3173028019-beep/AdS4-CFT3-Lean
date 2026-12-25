import AdS4CFT3.HydroSpectralGlobalRNCausalTraces
import AdS4CFT3.HydroSpectralGlobalRNSubtractedContour
import AdS4CFT3.HydroDensityStaticDispersion

/-!
# Actual unsubtracted RN static dispersion for every mixed source pair

There is no global spectral premise in this theorem. Analyticity of the
physical retarded observable, removal of the algebraically special zero,
stability of the polar boundary problem, UV falloff and conjugation
symmetry all enter as previously established properties of the RN BVP.
This controls the Kubo-weighted, not the bare, ultraviolet total.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

/-- Fixed nonzero momentum mixed spectral integral, in angular-frequency
measure dω. Neither the response nor its static value is a free input. -/
theorem physical_dispersion {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (u v : Source) : Integrable (fun ω:ℝ=>(boundary ha ν u v q ω).im/ω) ∧
      (∫ ω:ℝ, (boundary ha ν u v q ω).im/ω)=Real.pi*(boundary ha ν u v q 0).re := by
  obtain ⟨C,cn,R,H⟩:=causal_decay ap ha qn vn u v
  have axis (ω:ℝ) : (physical ha ν u v q (Rectangle.point 0 ω)).im= -(boundary ha ν u v q ω).im := by
    have e:Rectangle.point 0 ω=lap (-ω) := by unfold Rectangle.point lap; push_cast; ring
    rw [e,causal_axis ap ha qn]; exact (real_even_imag_odd ha ν u v q ω).2
  exact zero_frequency_integral (causal_analytic ap ha qn u v) cn H (causal_static_real ap ha qn u v) axis

/-- A formerly assumed interface is now realized by the actual global
bulk response and the ordinary KMS density fixed by its optical theorem.
The sequence need not go to zero or be monotone. -/
theorem realized_dispersion {a ν β : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (hb : 0<β)
    (u v : Source) (q : ℕ → ℝ) (qn : ∀n,q n≠0) :
    StaticDispersion β (boundary ha ν u v) (noise ha ν β u v) (reverseNoise ha ν β u v) q := by
  refine ⟨fun n=>ae_of_all _ (full_frequency_pair ap ha vn hb (qn n) u v),
    fun n=>(physical_dispersion ap ha (qn n) vn u v).1,?_⟩
  intro n
  rw [(physical_dispersion ap ha (qn n) vn u v).2]
  field_simp [Real.pi_ne_zero]

theorem physical_kubo_weight {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0) (hb : 0<β)
    (u v : Source) :
    Integrable (weigh (Kubo.kernel β) (noise ha ν β u v) q) ∧
    (∫ω:ℝ, Kubo.kernel β ω*noise ha ν β u v q ω)=(2*Real.pi/β)*(boundary ha ν u v q 0).re := by
  let D:=realized_dispersion ap ha vn hb u v (fun _=>q) (fun _=>qn)
  exact ⟨D.weighted_integrable hb 0,D.finite_momentum hb 0⟩

/-- Static passivity is an integrated consequence of the computed
real-frequency dissipative form, rather than a separately imposed
thermodynamic inequality. -/
theorem static_strict {a ν q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0)
    (v : Source) (nz : v≠0) : 0<(boundary ha ν v v q 0).re := by
  obtain ⟨H,E⟩:=physical_dispersion ap ha qn vn v v
  have P : ∀ᵐ ω:ℝ, 0<(boundary ha ν v v q ω).im/ω :=
    (volume.ae_ne (0:ℝ)).mono fun ω wn=>every_frequency_passive ap ha vn qn wn v nz
  have P0 : 0 ≤ᵐ[volume] (fun ω:ℝ=>(boundary ha ν v v q ω).im/ω) := P.mono (fun _ h=>h.le)
  have mass : 0<∫ω:ℝ,(boundary ha ν v v q ω).im/ω := by
    apply (integral_nonneg_of_ae P0).lt_of_ne
    intro h
    have Z:=(integral_eq_zero_iff_of_nonneg_ae P0 H).mp h.symm
    obtain ⟨x,pos,e⟩:=(P.and Z).exists
    exact pos.ne' e
  rw [E] at mass; exact (mul_pos_iff_of_pos_left Real.pi_pos).mp mass

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
