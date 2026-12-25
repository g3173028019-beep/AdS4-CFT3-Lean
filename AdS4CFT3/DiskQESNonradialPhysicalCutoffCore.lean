import AdS4CFT3.DiskQESNonradialFullQuartic
import AdS4CFT3.DiskQESPhysicalNonlinearCutoff

/-!
# Actual physical depth cutoff for a fully nonuniform spatial graph

The retained set of the log-radius graph h(t,φ) is determined by
z=R t exp(h(t,φ)), not by a fixed t cutoff or an assumed single ray
crossing. On the measured interior disk we separate the vacuum
density from the exact Gram area defect. The latter is integrable
by finite Jacobi energy and converges after regulator removal.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic
open AnnularRT RoughCutoff

local instance diskMeasureFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def fullRetained (p : ℝ) (h : ℝ×ℝ→ℝ) := {x:ℝ×ℝ | p*exp (-h x)≤x.1}
def fullVacuumCut (p : ℝ) (h : ℝ×ℝ→ℝ) :=
  ∫x in fullRetained p h,1/x.1^2 ∂diskMeasure
def fullPhysicalArea (p : ℝ) (h g q : ℝ×ℝ→ℝ) :=
  ∫x in fullRetained p h,density x.1 (g x) (q x) ∂diskMeasure

theorem measured_physical_depth {R δ : ℝ} (P : 0<R) (h : ℝ×ℝ→ℝ) (x : ℝ×ℝ):
    x∈fullRetained (δ/R) h ↔ δ≤depth x.1 (log R+h x) := by
  unfold fullRetained depth
  rw [mem_setOf_eq,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  rw [div_le_iff₀ P,exp_add,exp_log P];ring_nf

theorem full_retained_measurable (p : ℝ) {h : ℝ×ℝ→ℝ} (H : Measurable h):
    MeasurableSet (fullRetained p h) :=
  measurableSet_le (measurable_const.mul (measurable_exp.comp H.neg)) measurable_fst

theorem vacuum_cut_integrable {p m : ℝ} (P : 0<p) (M : 0<m)
    {h : ℝ×ℝ→ℝ} (H : Measurable h)
    (L : ∀φ,∀t∈Ioo (0:ℝ) 1,m≤exp (-h (t,φ))):
    Integrable ((fullRetained p h).indicator (fun x=>1/x.1^2)) diskMeasure := by
  have C : Integrable (fun _ : ℝ×ℝ=>1/(p*m)^2) diskMeasure:=integrable_const _
  apply C.mono' (((measurable_const.div (measurable_fst.pow_const 2)).indicator
    (full_retained_measurable p H)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth] with x X
  by_cases E:x∈fullRetained p h
  · have B:p*m≤x.1:=(mul_le_mul_of_nonneg_left (L x.2 x.1 X) P.le).trans E
    rw [indicator_of_mem E]
    change ‖1/x.1^2‖≤1/(p*m)^2
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (sq_nonneg x.1))]
    exact one_div_le_one_div_of_le (sq_pos_of_pos (mul_pos P M)) ((sq_le_sq₀ (mul_pos P M).le X.1.le).mpr B)
  · rw [indicator_of_notMem E,norm_zero];positivity

theorem true_full_defect_limit {h g q : ℝ×ℝ→ℝ} (H : Measurable h)
    (I : Integrable (fullQuad g q) diskMeasure) {M : ℝ} (M0 : 0<M)
    (B : ∀φ,∀t∈Ioo (0:ℝ) 1,exp (-h (t,φ))≤M):
    Tendsto (fun p:ℝ=>∫x in fullRetained p h,subDensity x.1 (g x) (q x) ∂diskMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 (fullAreaDefect g q 1)) := by
  let A:=fun x:ℝ×ℝ=>subDensity x.1 (g x) (q x)
  have AI:Integrable A diskMeasure:=by simpa [A] using exact_full_area_integrable I 1
  let F:=fun p:ℝ=>(fullRetained p h).indicator A
  have L : Tendsto (fun p=>∫x,F p x ∂diskMeasure) (𝓝[>] (0:ℝ)) (𝓝 (∫x,A x ∂diskMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F:=F) (fun x=>‖A x‖)
    · exact Eventually.of_forall fun p=>AI.aestronglyMeasurable.indicator (full_retained_measurable p H)
    · apply Eventually.of_forall; intro p
      apply ae_of_all; intro x; unfold F;by_cases X:x∈fullRetained p h <;>simp [X,norm_nonneg]
    · exact AI.norm
    · filter_upwards [ae_actual_depth] with x X
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (div_pos X.1 M0)] with p P
      have E : x∈fullRetained p h :=
        (mul_le_mul_of_nonneg_left (B x.2 x.1 X) P.1.le).trans ((lt_div_iff₀ M0).mp P.2).le
      simp [F,E]
  unfold fullAreaDefect; simp only [one_mul]
  apply L.congr; intro p
  unfold F; exact integral_indicator (full_retained_measurable p H)

theorem actual_full_cut_split {p m : ℝ} (P : 0<p) (M : 0<m)
    {h g q : ℝ×ℝ→ℝ} (H : Measurable h) (I : Integrable (fullQuad g q) diskMeasure)
    (L : ∀φ,∀t∈Ioo (0:ℝ) 1,m≤exp (-h (t,φ))) :
    fullPhysicalArea p h g q=fullVacuumCut p h+
      ∫x in fullRetained p h,subDensity x.1 (g x) (q x) ∂diskMeasure := by
  have A := vacuum_cut_integrable P M H L
  have AI : IntegrableOn (fun x:ℝ×ℝ=>1/x.1^2) (fullRetained p h) diskMeasure :=
    (integrable_indicator_iff (full_retained_measurable p H)).mp A
  have D := (exact_full_area_integrable I 1)
  have DI : IntegrableOn (fun x=>subDensity x.1 (g x) (q x)) (fullRetained p h) diskMeasure := by
    have J:=D.integrableOn (s:=fullRetained p h)
    simpa using J
  unfold fullPhysicalArea fullVacuumCut
  rw [←integral_add AI DI]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by simp only [subDensity,density,base_root];ring

#print axioms actual_full_cut_split
#print axioms true_full_defect_limit
end AdS4CFT3.DiskQES.Harmonic
