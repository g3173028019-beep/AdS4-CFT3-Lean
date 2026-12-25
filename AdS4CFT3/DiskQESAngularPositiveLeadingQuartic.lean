import AdS4CFT3.DiskQESAngularPositiveFiniteWeak
import AdS4CFT3.DiskQESAngularFiniteLeadingQuartic

/-!
# Actual bounded quartic geometric density for positive incoming mixtures

Both physical Green normalizations have bounded leading
quadratic density throughout the open disk. The exceptional
dipole's finite axis energy is retained rather than required to
vanish there. Finite sums retain bounded quadratic density;
the actual full quartic is integrable, together with all
interference terms. This gives the required genuinely mixed
cubic entropy coefficient without dropping dipole terms.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}
local instance positiveLeadingDiskFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem positive_mode_quad_bound {n : ℕ} (N : 0<n) {j : ℝ→ℝ} (J : InteriorSource j):
    ∃C≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→
      fullQuad (harmonicJetR n (deriv (positiveLeadingResponse n j))) (harmonicJetA n (positiveLeadingResponse n j)) x≤C := by
  by_cases E:n=1
  · subst n
    have S:=Dipole.compact_dipole_endpoints J
    obtain ⟨D,D0,B⟩:=Dipole.dipole_energy_interior_bound S
    refine ⟨D/2,by positivity,?_⟩
    intro x X
    have A:fullQuad (Dipole.leadingRadial j) (Dipole.leadingAngular j) x≤D/2:=
      (Dipole.dipole_measured_quad_control S X).2.trans (div_le_div_of_nonneg_right (B x.1 X) (by norm_num))
    simpa [positiveLeadingResponse,Dipole.leadingRadial,Dipole.leadingAngular] using A
  · have P:1<(n:ℝ):=by exact_mod_cast (show 1<n by omega)
    obtain ⟨D,HD⟩:=isCompact_Icc.exists_bound_of_continuousOn (response_energy_continuous_closed P J)
    refine ⟨|D|/2,by positivity,?_⟩
    intro x X
    have Z:responseEnergy n j x.1≤|D|:=by
      have F:=HD x.1 (Ioo_subset_Icc_self X)
      rw [Real.norm_eq_abs] at F
      exact (le_abs_self _).trans (F.trans (le_abs_self _))
    have A:fullQuad (leadingRadial n j) (leadingAngular n j) x≤|D|/2:=
      (harmonic_quad_control n J X).2.trans (div_le_div_of_nonneg_right Z (by norm_num))
    simpa [positiveLeadingResponse,E,leadingRadial,leadingAngular] using A

theorem positive_finite_leading_quad_bound (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,0<n i) (J : ∀i∈s,InteriorSource (j i)):
    ∃C≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→
      fullQuad (measuredGraphR (positiveFiniteLeading s n j)) (measuredGraphA (positiveFiniteLeading s n j)) x≤C := by
  let u:=fun i=>positiveLeadingResponse (n i) (j i)
  let A:=fun i=>harmonicJetR (n i) (deriv (u i))
  let B:=fun i=>harmonicJetA (n i) (u i)
  have H (i:ι) (I:i∈s):∃D≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (A i) (B i) x≤D:=
    positive_mode_quad_bound (N i I) (J i I)
  obtain ⟨C,C0,HC⟩:=finite_quad_uniform_bound s A B H
  have U:∀i∈s,radialC2 (u i):=fun i I=>(actual_positive_leading_mode (N i I) (J i I)).physical.equation.jets
  refine ⟨C,C0,?_⟩
  intro x X
  obtain ⟨t,φ⟩:=x
  unfold measuredGraphR measuredGraphA positiveFiniteLeading fullQuad
  change quadratic t (graphRadial (finiteGraph s (fun i=>(n i:ℝ)) u) t φ)
    (graphAngular (finiteGraph s (fun i=>(n i:ℝ)) u) t φ)≤C
  rw [finite_modal_radial_sum s n u U X φ,finite_modal_angular_sum s n u]
  exact HC (t,φ) X

theorem positive_finite_leading_measured_quartic (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,0<n i) (J : ∀i∈s,InteriorSource (j i)):
    Integrable (fullQuartic (measuredGraphR (positiveFiniteLeading s n j)) (measuredGraphA (positiveFiniteLeading s n j))) diskMeasure := by
  let h:=positiveFiniteLeading s n j
  have G:=positive_finite_leading_physical_graph s n j N J
  obtain ⟨C,C0,H⟩:=positive_finite_leading_quad_bound s n j N J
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

#print axioms positive_finite_leading_quad_bound
#print axioms positive_finite_leading_measured_quartic
end AdS4CFT3.DiskQES.Angular
