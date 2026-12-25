import AdS4CFT3.DiskQESAngularWeakCubicFluxComponents
import AdS4CFT3.DiskQESAngularCompactPhaseTrial

/-!
# Genuine scalar weak radial mode equations of the periodic cubic response

The full weak physical cubic equation can be tested with
every compact smooth radial bump times an arbitrary actual
integer-frequency phase. Fubini of the separately integrable
physical current work yields the one-dimensional weak
derivative of the radial current moment: its derivative is
the angular current moment. This is the actual mixed-source
mode equation, valid including q=0, q=1 and every real phase.
It does not suppose a priori an independently smooth
pointwise cubic Fourier expansion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def cubicRadialFluxMoment (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (n : ℕ) (α t : ℝ) :=
  ∫φ in Ioc (0:ℝ) (2*π),weakCubicRadialFlux h u (t,φ)*cos ((n:ℝ)*φ+α)

def cubicAngularFluxMoment (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (n : ℕ) (α t : ℝ) :=
  ∫φ in Ioc (0:ℝ) (2*π),weakCubicAngularFlux h u (t,φ)*(-(n:ℝ)*sin ((n:ℝ)*φ+α))

theorem actual_periodic_cubic_modal_weak_equation {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {η : ℝ→ℝ} (E : ContDiff ℝ 2 η) {a b : ℝ} (A : 0<a) (S : b<1) (K : ∀t∉Icc a b,η t=0)
    (n : ℕ) (α : ℝ):
    let u:=periodicCubicWeakCorrection H P B0 D
    Integrable (fun t=>cubicRadialFluxMoment h u n α t*deriv η t) (volume.restrict (Ioo (0:ℝ) 1)) ∧
    Integrable (fun t=>cubicAngularFluxMoment h u n α t*η t) (volume.restrict (Ioo (0:ℝ) 1)) ∧
    (∫t in Ioo (0:ℝ) 1,cubicRadialFluxMoment h u n α t*deriv η t+
      cubicAngularFluxMoment h u n α t*η t)=0 := by
  dsimp only
  let u:=periodicCubicWeakCorrection H P B0 D
  let g:=compactPhaseTrial n α η
  obtain ⟨G,Q⟩:=compact_phase_trial_physical E A S K n α
  have W:=(periodic_cubic_physical_weak_divergence H P G Q B0 D).2
  have RI:=cubic_flux_radial_work_integrable H G B0 D u
  have AI:=cubic_flux_angular_work_integrable H G B0 D u
  rw [integral_add RI AI] at W
  unfold diskMeasure at RI AI W
  have R:(fun t=>∫φ in Ioc (0:ℝ) (2*π),weakCubicRadialFlux h u (t,φ)*measuredGraphR g (t,φ))=
      fun t=>cubicRadialFluxMoment h u n α t*deriv η t:=by
    funext t
    unfold cubicRadialFluxMoment
    rw [←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun φ=>by
      change weakCubicRadialFlux h u (t,φ)*graphRadial (compactPhaseTrial n α η) t φ=
        weakCubicRadialFlux h u (t,φ)*cos ((n:ℝ)*φ+α)*deriv η t
      rw [compact_phase_radial E];unfold phaseModeR;ring
  have C:(fun t=>∫φ in Ioc (0:ℝ) (2*π),weakCubicAngularFlux h u (t,φ)*measuredGraphA g (t,φ))=
      fun t=>cubicAngularFluxMoment h u n α t*η t:=by
    funext t
    unfold cubicAngularFluxMoment
    rw [←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun φ=>by
      change weakCubicAngularFlux h u (t,φ)*graphAngular (compactPhaseTrial n α η) t φ=
        weakCubicAngularFlux h u (t,φ)*(-(n:ℝ)*sin ((n:ℝ)*φ+α))*η t
      rw [compact_phase_angular];unfold phaseModeA;ring
  have R0:=RI.integral_prod_left
  have C0:=AI.integral_prod_left
  rw [R] at R0
  rw [C] at C0
  rw [integral_prod _ RI,integral_prod _ AI,R,C] at W
  exact ⟨R0,C0,by rw [integral_add R0 C0];exact W⟩

#print axioms actual_periodic_cubic_modal_weak_equation
end AdS4CFT3.DiskQES.Angular
