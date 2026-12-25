import AdS4CFT3.DiskQESNonradialWeakFeedbackAreaExpansion
import AdS4CFT3.DiskQESAngularWeakCorrectedExactArea

/-!
# Actual nonlinear area of finite-energy weak feedback gradients

The true weak weighted vector with ε, ε² and ε³
coefficients is again equal to the exact measured nonlinear
area of the genuine unweighted representatives. Their
quadratic integral is exactly half the squared Hilbert
energy norm. The improved quartic bound then gives the
true area expansion through order four, retaining the
weak state-feedback second correction even without its
own quartic integrability.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def weakFeedbackVector {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u v : DiskEnergyHilbert) (eps : ℝ) :=
  eps • diskEnergyVector H+eps^2 • u+eps^3 • v

theorem weak_feedback_radial_component {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u v : DiskEnergyHilbert) (eps : ℝ):
    ((weakFeedbackVector H u v eps) 0 : ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      fun x=>eps*physicalWeightedR h x+eps^2*u 0 x+eps^3*v 0 x := by
  let w:DiskGradientL2:=(diskEnergyVector H) 0
  change ((eps • w+eps^2 • u 0+eps^3 • v 0 : DiskGradientL2):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] _
  filter_upwards [Lp.coeFn_add (eps•w+eps^2•u 0) (eps^3•v 0),Lp.coeFn_add (eps•w) (eps^2•u 0),
    Lp.coeFn_smul eps w,Lp.coeFn_smul (eps^2) (u 0),Lp.coeFn_smul (eps^3) (v 0),
    (physical_weighted_R_memLp H).coeFn_toLp] with x A B C D E F
  rw [A,Pi.add_apply,B,Pi.add_apply,C,D,E,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  change eps*((physical_weighted_R_memLp H).toLp (physicalWeightedR h)) x+eps^2*u 0 x+eps^3*v 0 x=_
  rw [F]

theorem weak_feedback_angular_component {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u v : DiskEnergyHilbert) (eps : ℝ):
    ((weakFeedbackVector H u v eps) 1 : ℝ×ℝ→ℝ)=ᵐ[diskMeasure]
      fun x=>eps*physicalWeightedA h x+eps^2*u 1 x+eps^3*v 1 x := by
  let w:DiskGradientL2:=(diskEnergyVector H) 1
  change ((eps • w+eps^2 • u 1+eps^3 • v 1 : DiskGradientL2):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] _
  filter_upwards [Lp.coeFn_add (eps•w+eps^2•u 1) (eps^3•v 1),Lp.coeFn_add (eps•w) (eps^2•u 1),
    Lp.coeFn_smul eps w,Lp.coeFn_smul (eps^2) (u 1),Lp.coeFn_smul (eps^3) (v 1),
    (physical_weighted_A_memLp H).coeFn_toLp] with x A B C D E F
  rw [A,Pi.add_apply,B,Pi.add_apply,C,D,E,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  change eps*((physical_weighted_A_memLp H).toLp (physicalWeightedA h)) x+eps^2*u 1 x+eps^3*v 1 x=_
  rw [F]

theorem weak_feedback_area_exact {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u v : DiskEnergyHilbert) (eps : ℝ):
    weakPhysicalAreaDefect (weakFeedbackVector H u v eps)=
      feedbackFullArea (measuredGraphR h) (measuredGraphA h) (weakUnweightedR u) (weakUnweightedA u)
        (weakUnweightedR v) (weakUnweightedA v) eps := by
  unfold weakPhysicalAreaDefect feedbackFullArea fullAreaDefect
  apply integral_congr_ae
  filter_upwards [ae_actual_depth,weak_feedback_radial_component H u v eps,weak_feedback_angular_component H u v eps] with x X R A
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  have E:=area_damped X 1 (eps*feedbackFullR (measuredGraphR h) (weakUnweightedR u) (weakUnweightedR v) eps x)
    (eps*feedbackFullR (measuredGraphA h) (weakUnweightedA u) (weakUnweightedA v) eps x)
  simp only [one_pow,one_mul] at E
  rw [E];unfold weakPhysicalAreaDensity weakJacobiDensity
  rw [R,A];congr 1
  unfold quadratic physicalWeightedR physicalWeightedA feedbackFullR weakUnweightedR weakUnweightedA
  have R0:sqrt (radialWeight x.1)*(eps*(measuredGraphR h x+eps*(u 0 x/sqrt (radialWeight x.1))+eps^2*(v 0 x/sqrt (radialWeight x.1))))=
      eps*(sqrt (radialWeight x.1)*measuredGraphR h x)+eps^2*u 0 x+eps^3*v 0 x:=by
    field_simp [(sqrt_pos.mpr P).ne'] <;> ring
  have A0:sqrt (angularWeight x.1)*(eps*(measuredGraphA h x+eps*(u 1 x/sqrt (angularWeight x.1))+eps^2*(v 1 x/sqrt (angularWeight x.1))))=
      eps*(sqrt (angularWeight x.1)*measuredGraphA h x)+eps^2*u 1 x+eps^3*v 1 x:=by
    field_simp [(sqrt_pos.mpr W).ne'] <;> ring
  rw [←R0,←A0,mul_pow (sqrt (radialWeight x.1)),mul_pow (sqrt (angularWeight x.1)),sq_sqrt P.le,sq_sqrt W.le]

theorem weak_energy_measured_quad_exact (u : DiskEnergyHilbert):
    (∫x,fullQuad (weakUnweightedR u) (weakUnweightedA u) x ∂diskMeasure)=‖u‖^2/2 := by
  rw [integral_congr_ae (weak_unweighted_quadratic_exact u),←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two]
  have R:=actual_L2_inner_real (Lp.memLp (u 0)) (Lp.memLp (u 0))
  have A:=actual_L2_inner_real (Lp.memLp (u 1)) (Lp.memLp (u 1))
  rw [Lp.toLp_coeFn] at R A
  rw [R,A]
  unfold weakJacobiDensity
  rw [integral_div,integral_add ((Lp.memLp (u 0)).integrable_sq) ((Lp.memLp (u 1)).integrable_sq)]
  simp only [pow_two]

theorem actual_weak_feedback_area_coefficient {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u v : DiskEnergyHilbert)
    (V : Integrable (fullQuartic (measuredGraphR h) (measuredGraphA h)) diskMeasure):
    Tendsto (fun eps:ℝ=>(weakPhysicalAreaDefect (weakFeedbackVector H u v eps)-eps^2*graphQuadValue h-
      eps^3*inner ℝ (diskEnergyVector H) u)/eps^4)
      (𝓝[≠] (0:ℝ)) (𝓝 (‖u‖^2/2+inner ℝ (diskEnergyVector H) v-graphQuarticValue h)) := by
  have E:=weak_feedback_full_area_expansion H.measuredR H.measuredA (weak_unweighted_radial_measurable u)
    (weak_unweighted_angular_measurable u) (weak_unweighted_radial_measurable v) (weak_unweighted_angular_measurable v)
    H.finiteQuad (weak_unweighted_quad_integrable u) (weak_unweighted_quad_integrable v) V
  rw [weak_energy_measured_quad_exact u,weak_unweighted_cross_actual_graph H v] at E
  apply E.congr
  intro eps
  rw [←weak_feedback_area_exact H u v eps,weak_unweighted_cross_actual_graph H u]
  rfl

#print axioms weak_feedback_area_exact
#print axioms actual_weak_feedback_area_coefficient
end AdS4CFT3.DiskQES.Angular
