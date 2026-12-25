import AdS4CFT3.HydroElectricRNTensorMetricReadout
import AdS4CFT3.HydroElectricRNChargedRelaxationIntegral
import AdS4CFT3.HydroElectricRNTensorTransportDictionary
import AdS4CFT3.HydroElectricRNThreeDimensionalShearBasis
/-! # Finite chemical bias: second-order stress response of the actual charged brane
At fixed subextremal horizon charge, the same regular tensor equation gives
the CFT stress Kubo expansion with its complete radial coefficient.
Shear viscosity depends only on area; the relaxation time is charge dependent.
Neither the quartic diffusion-pole slope nor an independently supplied
second-order constitutive number is used.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.FiniteBias
open Kernel Germ Trace Readout Dimensional Measurement ChargeCoefficient

def p (a h:ℝ):ℝ:=(1+a)*h^3
def tau (a h:ℝ):ℝ:=value a/h
def G {a:ℝ} (hot:a<3) (h:ℝ) (lam:ℂ):ℂ:=(p a h:ℂ)+(h:ℂ)^3*response hot (lam/(h:ℂ))
def model (a h:ℝ) (lam:ℂ):ℂ:=(p a h:ℂ)+(h:ℂ)^2*lam-(h:ℂ)^2*(tau a h:ℂ)*lam^2

theorem gravitational_readout {a h:ℝ} (hot:a<3) (hp:0<h) (lam:ℂ) :
    Tendsto (fun r:ℝ=>(p a h:ℂ)+metricCut hot h lam r) atTop (𝓝 (G hot h lam)) :=
  (physical_metric_limit hot hp lam).const_add (p a h:ℂ)

theorem true_kubo_bound {a h:ℝ} (hot:a<3) (hp:0<h) {lam:ℂ}
    (small:‖lam/(h:ℂ)‖*cost hot≤1/2) :
    ‖G hot h lam-model a h lam‖≤(1+2*‖seed hot‖*(cost hot)^2)*‖lam‖^3 := by
  let l:=lam/(h:ℂ);let C:=1+2*‖seed hot‖*(cost hot)^2
  have eq:relaxation hot=(value a:ℂ):=charge_formula hot
  have norm:‖(h:ℂ)‖=h:=by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
  have e:G hot h lam-model a h lam=(h:ℂ)^3*(response hot l-(l-l^2*relaxation hot)):=by
    unfold G model tau l;rw [eq];push_cast;field_simp [Complex.ofReal_ne_zero.mpr hp.ne'];ring
  rw [e,norm_mul,norm_pow]
  calc _≤‖(h:ℂ)‖^3*(C*‖l‖^3):=mul_le_mul_of_nonneg_left (true_relaxation_error hot small) (by positivity)
       _=_:=by unfold l C;rw [norm_div,norm];field_simp [hp.ne'] <;>ring

theorem neutral_reduction (h:ℝ) :
    tau 0 h=Transport.tau h:=by unfold tau Transport.tau;rw [at_neutral]

/-- Real-frequency convention lam=−iω. This sign is sometimes obscured
when quoting a coefficient computed initially on Euclidean frequencies. -/
theorem real_frequency (a h ω:ℝ) :
    model a h (-Complex.I*ω)=
      (p a h:ℂ)-Complex.I*(h:ℂ)^2*(ω:ℂ)+(h:ℂ)^2*(tau a h:ℂ)*(ω:ℂ)^2 := by
  unfold model;ring_nf;rw [Complex.I_sq];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.FiniteBias
