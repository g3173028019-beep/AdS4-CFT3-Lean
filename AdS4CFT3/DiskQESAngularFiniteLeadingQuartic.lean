import AdS4CFT3.DiskQESAngularActualFinitePhysicalCorrection

/-!
# True finite quartic geometric energy of the mixed leading graph

The actual leading ordinary Green responses each have bounded
physical quadratic energy, including the whole interior. Finite
sums preserve bounded quadratic energy by the exact positive
cross-energy inequality. The true full mixed quartic density is
t² Q²/2, hence bounded and integrable on the actual disk measure.
This is the measured quartic input for the weak-stationary cubic
shape entropy of a finite superposition, not a sum of isolated
single-mode quartic approximations.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

local instance finiteLeadingDiskFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem quadratic_add_bound {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q r s : ℝ):
    quadratic t (p+r) (q+s)≤2*(quadratic t p q+quadratic t r s) := by
  have A:=quadratic_cross_bounds T p q r s
  have B:crossDensity t p q r s≤quadratic t p q+quadratic t r s:=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using A)
  have E:quadratic t (p+r) (q+s)=quadratic t p q+quadratic t r s+crossDensity t p q r s:=by
    unfold quadratic crossDensity;ring
  rw [E];linarith only [B]

theorem finite_quad_uniform_bound (s : Finset ι) (A B : ι→ℝ×ℝ→ℝ)
    (H : ∀i∈s,∃D≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (A i) (B i) x≤D):
    ∃C≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (fun x=>∑i∈s,A i x) (fun x=>∑i∈s,B i x) x≤C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,?_⟩
    intro x X;unfold fullQuad quadratic;simp
  | @insert i s hi IH =>
    obtain ⟨A0,A0p,HA⟩:=H i (Finset.mem_insert_self _ _)
    obtain ⟨B0,B0p,HB⟩:=IH (fun k K=>H k (Finset.mem_insert_of_mem K))
    refine ⟨2*(A0+B0),by positivity,?_⟩
    intro x X
    unfold fullQuad
    dsimp only []
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    apply (quadratic_add_bound X _ _ _ _).trans
    have D:=HA x X
    have E:=HB x X
    unfold fullQuad at D E
    linarith only [D,E]

theorem finite_leading_quad_bound (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)):
    ∃C≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→
      fullQuad (measuredGraphR (actualFiniteLeading s n j)) (measuredGraphA (actualFiniteLeading s n j)) x≤C := by
  let A:=fun i=>leadingRadial (n i) (j i)
  let B:=fun i=>leadingAngular (n i) (j i)
  have H (i:ι) (I:i∈s):∃D≥0,∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (A i) (B i) x≤D:=by
    have P:1<n i:=by have E:=N i I;omega
    have Q:1<(n i:ℝ):=by exact_mod_cast P
    obtain ⟨D,HD⟩:=isCompact_Icc.exists_bound_of_continuousOn (response_energy_continuous_closed Q (J i I))
    refine ⟨|D|/2,by positivity,?_⟩
    intro x X
    have Z:responseEnergy (n i) (j i) x.1≤|D|:=by
      have E:=HD x.1 (Ioo_subset_Icc_self X)
      rw [Real.norm_eq_abs] at E
      exact (le_abs_self _).trans (E.trans (le_abs_self _))
    exact (harmonic_quad_control (n i) (J i I) X).2.trans (div_le_div_of_nonneg_right Z (by norm_num))
  obtain ⟨C,C0,HC⟩:=finite_quad_uniform_bound s A B H
  have U:∀i∈s,radialC2 (response (n i) (j i)):=by
    intro i I;have P:1<n i:=by have E:=N i I;omega
    exact response_radial_C2 (by exact_mod_cast P) (J i I)
  refine ⟨C,C0,?_⟩
  intro x X
  obtain ⟨t,φ⟩:=x
  unfold measuredGraphR measuredGraphA actualFiniteLeading
  change quadratic t (graphRadial (finiteGraph s (fun i=>(n i:ℝ)) (fun i=>response (n i) (j i))) t φ)
    (graphAngular (finiteGraph s (fun i=>(n i:ℝ)) (fun i=>response (n i) (j i))) t φ)≤C
  rw [finite_graph_radial s _ _ U X φ,finite_graph_angular]
  have F:=HC (t,φ) X
  unfold fullQuad A B leadingRadial leadingAngular harmonicJetR harmonicJetA waveFlux wave at F
  simp only [mul_zero,zero_mul,zero_add,add_zero] at F
  unfold finiteRadialJet finiteAngularJet
  rw [←Finset.sum_neg_distrib]
  change quadratic t (∑i∈s,deriv (response (n i) (j i)) t*cos ((n i:ℝ)*φ))
    (∑i∈s,-((n i:ℝ)*response (n i) (j i) t*sin ((n i:ℝ)*φ)))≤C
  have E:(∑i∈s,-((n i:ℝ)*response (n i) (j i) t*sin ((n i:ℝ)*φ)))=
      ∑i∈s,-(n i:ℝ)*response (n i) (j i) t*sin ((n i:ℝ)*φ):=by
    apply Finset.sum_congr rfl;intro i I;ring
  rw [E];exact F

theorem finite_leading_measured_quartic (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)):
    Integrable (fullQuartic (measuredGraphR (actualFiniteLeading s n j)) (measuredGraphA (actualFiniteLeading s n j))) diskMeasure := by
  let h:=actualFiniteLeading s n j
  have G:=actual_finite_leading_physical_graph s n j N J
  obtain ⟨C,C0,H⟩:=finite_leading_quad_bound s n j N J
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

#print axioms finite_leading_quad_bound
#print axioms finite_leading_measured_quartic
end AdS4CFT3.DiskQES.Angular
