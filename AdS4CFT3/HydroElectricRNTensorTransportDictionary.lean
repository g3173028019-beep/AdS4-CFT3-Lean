import AdS4CFT3.HydroElectricRNTensorPhysicalCounterterm
import AdS4CFT3.HydroElectricRNTensorIngoingUniqueness
import AdS4CFT3.HydroElectricRNNeutralRelaxationValue
import AdS4CFT3.HydroElectricRNSecondOrderKubo
/-!
# Neutral AdS₄ shear relaxation time from the true retarded tensor field

This uses the actual complex frequency solution, its exterior equation and
physical uniqueness, the cutoff intrinsic counterterm, and the ordinary
boundary limit. The quadratic Wilson coefficient is extracted from the
stress response, not the possibly contaminated quartic shear pole. In units
16πG₄=1, p=h³, η=h², T=3h/(4π) with horizon radius h.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Transport
open Kernel Germ Radial Trace Readout
abbrev neutralHot:(0:ℝ)<3:=by norm_num

def retarded (h:ℝ) (lam:ℂ):ℂ:=(h:ℂ)^3+(h:ℂ)^3*response neutralHot (lam/(h:ℂ))
def viscosity (h:ℝ):ℝ:=h^2
def tau (h:ℝ):ℝ:=Neutral.coefficient/h
def temperature (h:ℝ):ℝ:=3*h/(4*Real.pi)

theorem boundary_retarded (h:ℝ) (lam:ℂ) :
    let l:=lam/(h:ℂ);let V:=slope neutralHot l
    Tendsto (fun u=>(h:ℂ)^3+(h:ℂ)^3*byCut 0 V l u) (𝓝[>] (0:ℝ)) (𝓝 (retarded h lam)) := by
  simp only;exact ((physical_stress_limit 0 _ _).const_mul ((h:ℂ)^3)).const_add ((h:ℂ)^3)

theorem coefficient_match {h:ℝ} (hp:0<h) (lam:ℂ) :
    (h:ℂ)^3+(h:ℂ)^3*(lam/(h:ℂ)-(lam/(h:ℂ))^2*relaxation neutralHot)=
      (h:ℂ)^3+(viscosity h:ℂ)*lam-(viscosity h:ℂ)*(tau h:ℂ)*lam^2 := by
  have hv:relaxation neutralHot=(Neutral.coefficient:ℂ):=Neutral.neutral_coefficient
  rw [hv];unfold viscosity tau;push_cast;field_simp [Complex.ofReal_ne_zero.mpr hp.ne'];ring

theorem controlled_kubo {h:ℝ} (hp:0<h) {lam:ℂ} (small:‖lam/(h:ℂ)‖*cost neutralHot≤1/2) :
    ‖retarded h lam-((h:ℂ)^3+(viscosity h:ℂ)*lam-(viscosity h:ℂ)*(tau h:ℂ)*lam^2)‖≤
      (1+2*‖seed neutralHot‖*(cost neutralHot)^2)*‖lam‖^3 := by
  let l:=lam/(h:ℂ);let C:=1+2*‖seed neutralHot‖*(cost neutralHot)^2
  rw [←coefficient_match hp lam]
  change ‖(h:ℂ)^3+(h:ℂ)^3*response neutralHot l-((h:ℂ)^3+(h:ℂ)^3*(l-l^2*relaxation neutralHot))‖≤C*‖lam‖^3
  rw [show (h:ℂ)^3+(h:ℂ)^3*response neutralHot l-((h:ℂ)^3+(h:ℂ)^3*(l-l^2*relaxation neutralHot))=
    (h:ℂ)^3*(response neutralHot l-(l-l^2*relaxation neutralHot)) by ring,norm_mul,norm_pow]
  calc _≤‖(h:ℂ)‖^3*(C*‖l‖^3):=mul_le_mul_of_nonneg_left (true_relaxation_error neutralHot small) (by positivity)
       _=_:=by unfold l;rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le];field_simp [hp.ne']

theorem dimensionless_relaxation {h:ℝ} (hp:0<h):
    tau h*temperature h=(18-9*Real.log 3+Real.sqrt 3*Real.pi)/(24*Real.pi) := by
  have pos:Real.sqrt (3:ℝ)≠0:=by positivity
  unfold tau temperature Neutral.coefficient
  field_simp [hp.ne',pos,Real.pi_ne_zero];ring_nf;rw [Real.sq_sqrt (show 0≤(3:ℝ) by norm_num)];ring

theorem positive_relaxation {h:ℝ} (hp:0<h):0<tau h := by
  rw [tau,←Neutral.closed_integral];apply div_pos _ hp
  have C:Continuous Neutral.integrand:=by
    unfold Neutral.integrand;exact (by fun_prop:Continuous fun u:ℝ=>1+u^2).div (by unfold Neutral.denominator;fun_prop) (fun u=>(Neutral.den_pos u).ne')
  have pp (u:ℝ):0<Neutral.integrand u:=div_pos (by positivity) (Neutral.den_pos u)
  apply intervalIntegral.integral_pos zero_lt_one C.continuousOn (fun x _=>(pp x).le)
  exact ⟨1/2,by constructor <;>norm_num,pp (1/2)⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Transport
