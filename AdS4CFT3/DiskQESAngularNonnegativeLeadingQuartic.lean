import AdS4CFT3.DiskQESAngularNonnegativeFiniteWeak
import AdS4CFT3.DiskQESAngularPositiveLeadingQuartic

/-!
# The finite measured mixed quartic with an incoming radial mode

The actual radial physical energy is bounded by the explicit
continuous tail-mean expression on the closed coordinate chart.
Together with exceptional dipole and ordinary positive-mode
bounds this supplies genuine mixed quartic integrability for
any finite nonnegative incoming harmonic family.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}
local instance nonnegativeLeadingDiskFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem nonnegative_mode_quad_bound (n : ℕ) {j : ℝ→ℝ} (J : InteriorSource j):
    ∃C≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→
      fullQuad (harmonicJetR n (deriv (nonnegativeLeadingResponse n j)))
        (harmonicJetA n (nonnegativeLeadingResponse n j)) x≤C := by
  by_cases E:n=0
  · subst n
    obtain ⟨D,HD⟩:=isCompact_Icc.exists_bound_of_continuousOn (radial_mixed_energy_closed_cont J.continuous)
    refine ⟨|D|/2,by positivity,?_⟩
    intro x X
    have A:radialMixedEnergy j x.1≤|D|:=by
      have B:=HD x.1 (Ioo_subset_Icc_self X)
      rw [Real.norm_eq_abs] at B
      exact (le_abs_self _).trans (B.trans (le_abs_self _))
    have H:fullQuad (radialMixedR j) (radialMixedA j) x≤|D|/2:=by
      rw [radial_mixed_quad_formula J.continuous]
      exact div_le_div_of_nonneg_right A (by norm_num)
    simpa [nonnegativeLeadingResponse,radialMixedR,radialMixedA] using H
  · simpa [nonnegativeLeadingResponse,E] using positive_mode_quad_bound (Nat.pos_of_ne_zero E) J

theorem nonnegative_finite_leading_quad_bound (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    ∃C≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→
      fullQuad (measuredGraphR (nonnegativeFiniteLeading s n j)) (measuredGraphA (nonnegativeFiniteLeading s n j)) x≤C := by
  let u:=fun i=>nonnegativeLeadingResponse (n i) (j i)
  let A:=fun i=>harmonicJetR (n i) (deriv (u i))
  let B:=fun i=>harmonicJetA (n i) (u i)
  have H (i:ι) (I:i∈s):∃D≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (A i) (B i) x≤D:=
    nonnegative_mode_quad_bound (n i) (J i I)
  obtain ⟨C,C0,HC⟩:=finite_quad_uniform_bound s A B H
  have U:∀i∈s,radialC2 (u i):=fun i I=>(actual_nonnegative_leading_mode (n i) (J i I)).physical.equation.jets
  refine ⟨C,C0,?_⟩
  intro x X
  obtain ⟨t,φ⟩:=x
  unfold measuredGraphR measuredGraphA nonnegativeFiniteLeading fullQuad
  change quadratic t (graphRadial (finiteGraph s (fun i=>(n i:ℝ)) u) t φ)
    (graphAngular (finiteGraph s (fun i=>(n i:ℝ)) u) t φ)≤C
  rw [finite_modal_radial_sum s n u U X φ,finite_modal_angular_sum s n u]
  exact HC (t,φ) X

theorem nonnegative_finite_leading_measured_quartic (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    Integrable (fullQuartic (measuredGraphR (nonnegativeFiniteLeading s n j)) (measuredGraphA (nonnegativeFiniteLeading s n j))) diskMeasure := by
  let h:=nonnegativeFiniteLeading s n j
  have G:=nonnegative_finite_leading_physical_graph s n j J
  obtain ⟨C,C0,H⟩:=nonnegative_finite_leading_quad_bound s n j J
  have P0:AEMeasurable (fun x:ℝ×ℝ=>radialWeight x.1) diskMeasure:=
    (by unfold radialWeight AnnularRT.ang;fun_prop:Measurable (fun x:ℝ×ℝ=>radialWeight x.1)).aemeasurable
  have Q0:AEMeasurable (fun x:ℝ×ℝ=>angularWeight x.1) diskMeasure:=
    (by unfold angularWeight AnnularRT.ang;fun_prop:Measurable (fun x:ℝ×ℝ=>angularWeight x.1)).aemeasurable
  have M:AEMeasurable (fullQuad (measuredGraphR h) (measuredGraphA h)) diskMeasure:=by
    have A:=G.measuredR
    have B:=G.measuredA
    unfold fullQuad quadratic;fun_prop
  have P1:AEMeasurable (fun x:ℝ×ℝ=>x.1) diskMeasure:=measurable_fst.aemeasurable
  have M1:AEMeasurable (fun x:ℝ×ℝ=>x.1^2*(fullQuad (measuredGraphR h) (measuredGraphA h) x)^2/2) diskMeasure:=by fun_prop
  have M2:AEMeasurable (fullQuartic (measuredGraphR h) (measuredGraphA h)) diskMeasure:=by
    apply M1.congr
    filter_upwards [ae_actual_depth] with x X
    exact (actual_quad_quartic_relation X _ _).symm
  apply (integrable_const (C^2/2)).mono' M2.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have A:0≤fullQuad (measuredGraphR h) (measuredGraphA h) x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  have B:=H x X
  have E:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
  unfold fullQuartic
  rw [Real.norm_of_nonneg (quartic_nonneg _ _),actual_quad_quartic_relation X]
  change x.1^2*(fullQuad (measuredGraphR h) (measuredGraphA h) x)^2/2≤C^2/2
  have D:=mul_le_mul_of_nonneg_right E (sq_nonneg (fullQuad (measuredGraphR h) (measuredGraphA h) x))
  have L:=(sq_le_sq₀ A C0).mpr B
  nlinarith only [D,L]


#print axioms nonnegative_finite_leading_quad_bound
#print axioms nonnegative_finite_leading_measured_quartic
end AdS4CFT3.DiskQES.Angular
