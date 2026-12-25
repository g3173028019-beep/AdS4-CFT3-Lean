import AdS4CFT3.HydroNonlinearRNRetunedDetector
import AdS4CFT3.HydroSpectralGlobalRNAbsorptionBudget

/-!
# Source-normalized physical-momentum spectroscopy of an RN thermal state

ω and K in this file are dimensional boundary frequency and momentum;
the two master fields are evaluated at (ω/r,K/r). We use the same
force-source normalization rT and electric unit as the independent
grand-canonical Hessian match. The exact spectral sum rule then measures
the one-point stress and charge densities, not arbitrary OPE constants.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN

def physicalContinuum (T K : ℝ) (u v : Source) :=
  T*(K^4*u.1*v.1+K^2*u.2*v.2)

def physicalSubleading (T P N K : ℝ) (u v : Source) :=
  T*K^2*(3*P*u.1*v.1+N*(u.1*v.2+u.2*v.1))

def dimensionalAxis {Q : ℝ} (hot : Q^2<3) (r K : ℝ) (u v : Source) (ω : ℝ) : ℂ :=
  ((r*RN.horizonTemp Q r:ℝ):ℂ)*GlobalRN.boundary hot (Grand.electricUnit Q r)
    (forceSource u) (forceSource v) (K/r) (ω/r)

def dimensionalRemainder {Q : ℝ} (hot : Q^2<3) (r K : ℝ) (u v : Source) (ω : ℝ) : ℝ :=
  ω*(dimensionalAxis hot r K u v ω).im-physicalContinuum (RN.horizonTemp Q r) K u v

theorem continuum_units {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (K : ℝ) (u v : Source) :
    r^2*RN.horizonTemp Q r*uvMatrix (Q^2) ((K/r)^2) (electricUnit Q r) (forceSource u) (forceSource v)=
      physicalContinuum (RN.horizonTemp Q r) K u v := by
  rw [unit_eq qp rp]
  unfold uvMatrix physicalContinuum forceSource; dsimp
  field_simp [qp.ne',rp.ne']; ring

theorem subleading_units {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (K : ℝ) (u v : Source) :
    r^3*RN.horizonTemp Q r*secondMatrix (Q^2) ((K/r)^2) (electricUnit Q r) (forceSource u) (forceSource v)=
      physicalSubleading (RN.horizonTemp Q r) (RN.pressure Q r) (RN.numberDensity Q r) K u v := by
  rw [unit_eq qp rp]; unfold secondMatrix traceRoot physicalSubleading RN.pressure RN.numberDensity forceSource
  dsimp; field_simp [qp.ne',rp.ne']; ring

theorem axis_units {Q : ℝ} (hot : Q^2<3) (r K : ℝ) (u v : Source) (ω : ℝ) :
    (dimensionalAxis hot r K u v ω).im=r*RN.horizonTemp Q r*
       (boundary hot (electricUnit Q r) (forceSource u) (forceSource v) (K/r) (ω/r)).im := by
  simp [dimensionalAxis,Complex.mul_im]

theorem remainder_units {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (K : ℝ)
    (u v : Source) (ω : ℝ) :
    dimensionalRemainder hot r K u v ω=r^2*RN.horizonTemp Q r*
      absorptionRemainder hot (electricUnit Q r) (forceSource u) (forceSource v) (K/r) (ω/r) := by
  unfold dimensionalRemainder absorptionRemainder
  rw [axis_units,←continuum_units qp rp]
  field_simp [rp.ne']

theorem dimensional_uv {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (K : ℝ)
    (u v : Source) :
    Tendsto (fun ω:ℝ=>ω*(dimensionalAxis hot r K u v ω).im) atTop
      (𝓝 (physicalContinuum (RN.horizonTemp Q r) K u v)) := by
  have t:Tendsto (fun ω:ℝ=>ω/r) atTop atTop := tendsto_id.atTop_div_const rp
  have b:=(real_uv (q:=K/r) (sq_pos_of_pos qp) hot (unit_positive qp rp).ne' (forceSource u)
      (forceSource v) tendsto_abs_atTop_atTop).comp t
  have h:=b.const_mul (r^2*RN.horizonTemp Q r)
  rw [continuum_units qp rp] at h
  apply h.congr; intro ω; rw [axis_units]; dsimp only [Function.comp_apply]
  field_simp [rp.ne']

/-- Exact finite physical-K observable. The subtraction is itself
the measured large-frequency limit; there is no counterterm ambiguity
in the equality or a conditional principal-value prescription. -/
theorem dimensional_sum {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0)
    (u v : Source) :
    Integrable (dimensionalRemainder hot r K u v) ∧
    (∫ω:ℝ,dimensionalRemainder hot r K u v ω)=
      Real.pi*physicalSubleading (RN.horizonTemp Q r) (RN.pressure Q r) (RN.numberDensity Q r) K u v := by
  let T:=RN.horizonTemp Q r
  let F:=absorptionRemainder hot (electricUnit Q r) (forceSource u) (forceSource v) (K/r)
  obtain ⟨I,M⟩:=first_absorption_sum (sq_pos_of_pos qp) hot (div_ne_zero kn rp.ne') (unit_positive qp rp).ne'
    (forceSource u) (forceSource v)
  have id:dimensionalRemainder hot r K u v=fun ω=>r^2*T*F (r⁻¹*ω) := by
    funext ω; rw [remainder_units qp rp,show ω/r=r⁻¹*ω by ring]
  rw [id]
  refine ⟨((I.comp_mul_left' (inv_ne_zero rp.ne')).const_mul _),?_⟩
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left,abs_of_pos rp,smul_eq_mul]
  change r^2*T*(r*(∫ω:ℝ,F ω))=_
  change (∫ω:ℝ,F ω)=_ at M; rw [M,←subleading_units qp rp]
  unfold T; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
