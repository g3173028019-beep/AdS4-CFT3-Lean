import AdS4CFT3.DiskQESNonradialQuarticHarmonic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Genuine full two-dimensional quartic graph-area response

Use the product of the actual radial and angular measures rather than
a pointwise angular expansion. Under finite quadratic and quartic
geometric energy, dominated convergence gives the full integrated
fourth variation. For a prescribed harmonic it equals the explicitly
computed radial integral of the mixed angular quartic. This is the
geometric fixed-path contribution to generalized entropy, not by
itself the globally optimized nonlinear saddle.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Harmonic

def diskMeasure : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) (2*π)))

def fullQuad (g q : ℝ×ℝ→ℝ) (x : ℝ×ℝ) := quadratic x.1 (g x) (q x)
def fullQuartic (g q : ℝ×ℝ→ℝ) (x : ℝ×ℝ) := quartic x.1 (g x) (q x)

def fullAreaDefect (g q : ℝ×ℝ→ℝ) (eps : ℝ) :=
  ∫x,subDensity x.1 (eps*g x) (eps*q x) ∂diskMeasure

theorem ae_actual_depth : ∀ᵐx ∂diskMeasure,x.1∈Ioo (0:ℝ) 1 := by
  unfold diskMeasure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
  exact Eventually.of_forall fun _=>T

theorem exact_full_area_integrable {g q : ℝ×ℝ→ℝ} (I : Integrable (fullQuad g q) diskMeasure) (eps : ℝ) :
    Integrable (fun x=>subDensity x.1 (eps*g x) (eps*q x)) diskMeasure := by
  let F:=fun x:ℝ×ℝ=>eps^2*damped eps x.1 (fullQuad g q x)
  have H : Integrable (fun x:ℝ×ℝ=>damped eps x.1 (fullQuad g q x)) diskMeasure := by
    apply I.mono'
    · exact ((damped_cont eps).measurable.comp_aemeasurable
        (measurable_fst.aemeasurable.prodMk I.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    · filter_upwards [ae_actual_depth] with x X
      obtain ⟨A,B⟩:=damping_bounds (quadratic_nonneg (Ioo_subset_Icc_self X) (g x) (q x)) eps x.1
      change ‖damped eps x.1 (quadratic x.1 (g x) (q x))‖≤quadratic x.1 (g x) (q x)
      rw [Real.norm_eq_abs,abs_of_nonneg A]; exact B
  apply (H.const_mul (eps^2)).congr
  filter_upwards [ae_actual_depth] with x X
  exact (area_damped X eps (g x) (q x)).symm

theorem full_area_quartic_limit {g q : ℝ×ℝ→ℝ}
    (I : Integrable (fullQuad g q) diskMeasure) (J : Integrable (fullQuartic g q) diskMeasure) :
    Tendsto (fun eps:ℝ=>(fullAreaDefect g q eps-eps^2*(∫x,fullQuad g q x ∂diskMeasure))/eps^4)
      (𝓝[≠] (0:ℝ)) (𝓝 (-(∫x,fullQuartic g q x ∂diskMeasure))) := by
  let P:=fullQuartic g q; let Q:=fullQuad g q
  let F:=fun eps (x:ℝ×ℝ)=>dampedQuartic eps x.1 (Q x) (P x)
  have H : Tendsto (fun eps:ℝ=>∫x,F eps x ∂diskMeasure) (𝓝 (0:ℝ)) (𝓝 (∫x,-P x ∂diskMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F:=F) P
    · apply Eventually.of_forall; intro eps
      exact ((damped_quartic_cont eps).measurable.comp_aemeasurable
        (measurable_fst.aemeasurable.prodMk (I.aestronglyMeasurable.aemeasurable.prodMk J.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable
    · apply Eventually.of_forall; intro eps
      filter_upwards [ae_actual_depth] with x X
      exact damped_quartic_bound (quadratic_nonneg (Ioo_subset_Icc_self X) _ _) (quartic_nonneg _ _) eps x.1
    · exact J
    · apply ae_of_all; intro x
      have C0 : Continuous (fun eps:ℝ=>sqrt (1+2*eps^2*x.1^2*Q x)):=by fun_prop
      have C : Continuous (fun eps:ℝ=>F eps x):=continuous_const.div ((continuous_const.add C0).pow 2)
        (fun eps=>pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _))))
      have L:=C.continuousAt.tendsto (x:=(0:ℝ))
      change Tendsto (fun eps:ℝ=>F eps x) _ (𝓝 (F 0 x)) at L
      rw [show F 0 x= -P x from damped_quartic_zero _ _ _] at L; exact L
  rw [integral_neg] at H
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have O : eps≠0:=by simpa using E
  have D : fullAreaDefect g q eps-eps^2*(∫x,fullQuad g q x ∂diskMeasure)=eps^4*(∫x,F eps x ∂diskMeasure) := by
    unfold fullAreaDefect
    rw [←integral_const_mul,←integral_sub (exact_full_area_integrable I eps) (I.const_mul _),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_actual_depth] with x X
    exact exact_quartic_difference X _ _ eps
  rw [D]; field_simp [O]

def harmonicJetR (n : ℝ) (v : ℝ→ℝ) (z : ℝ×ℝ) := wave n (v z.1) 0 z.2
def harmonicJetA (n : ℝ) (u : ℝ→ℝ) (z : ℝ×ℝ) := waveFlux n (u z.1) 0 z.2

theorem full_harmonic_quartic {n : ℕ} (N : 0<n) {u v : ℝ→ℝ}
    (I : Integrable (fullQuartic (harmonicJetR n v) (harmonicJetA n u)) diskMeasure) :
    (∫z,fullQuartic (harmonicJetR n v) (harmonicJetA n u) z ∂diskMeasure)=
      ∫t in Ioo (0:ℝ) 1,harmonicQuartic n t (u t) (v t) := by
  unfold diskMeasure at *
  rw [integral_prod _ I]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  change (∫φ in Ioc (0:ℝ) (2*π),quartic t (wave n (v t) 0 φ) (waveFlux n (u t) 0 φ))=harmonicQuartic n t (u t) (v t)
  rw [←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  exact actual_harmonic_quartic N t (u t) (v t)

theorem fixed_path_full_entropy_cubic {n : ℕ} (N : 0<n) {u v : ℝ→ℝ}
    (I : Integrable (fullQuad (harmonicJetR n v) (harmonicJetA n u)) diskMeasure)
    (J : Integrable (fullQuartic (harmonicJetR n v) (harmonicJetA n u)) diskMeasure) :
    Tendsto (fun eps:ℝ=>(fullAreaDefect (harmonicJetR n v) (harmonicJetA n u) eps/eps-
      eps*(∫z,fullQuad (harmonicJetR n v) (harmonicJetA n u) z ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(∫t in Ioo (0:ℝ) 1,harmonicQuartic n t (u t) (v t)))) := by
  have H:=full_area_quartic_limit I J
  rw [full_harmonic_quartic N J] at H
  apply (H.mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with eps (E:0<eps)
  field_simp [E.ne'] <;> ring

#print axioms full_area_quartic_limit
#print axioms fixed_path_full_entropy_cubic
end AdS4CFT3.DiskQES.Harmonic
