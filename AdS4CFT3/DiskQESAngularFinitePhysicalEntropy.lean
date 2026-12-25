import AdS4CFT3.DiskQESAngularActualFinitePhysicalCorrection

/-!
# Actual finite physical-z entropy of a corrected inhomogeneous graph

For leading and correcting physical finite graphs, uniform cubic
height bounds give the true z-level UV trace. The true corrected
radial/angular graph derivatives are the corresponding linear
combinations, whose measured quadratic energy is finite. The
physical cutoff finite part is thus the exact shape entropy,
with the actual geometrical area and the actual affine entropy
source term. This works for the fully mixed finite correction,
not merely a sum of separately optimized pure modes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic RoughCutoff
variable {ι : Type*}

local instance mixedEntropyFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def finiteAffineForce (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ) (x : ℝ×ℝ) :=
  ∑i∈s,j i x.1*cos ((n i:ℝ)*x.2)

def affineSourceValue (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) :=
  ∫x,F x*measuredGraphHeight h x ∂diskMeasure

theorem finite_affine_source_measured (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):Measurable (finiteAffineForce s n j) := by
  unfold finiteAffineForce
  apply Finset.measurable_sum
  intro i I
  exact (((J i I).continuous.measurable).comp measurable_fst).mul (measurable_cos.comp (measurable_const.mul measurable_snd))

theorem finite_affine_source_bound (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|finiteAffineForce s n j (t,φ)|≤C := by
  classical
  have H (i:ι) (I:i∈s):∃D≥0,∀t∈Icc (0:ℝ) 1,|j i t|≤D:=by
    obtain ⟨D,HD⟩:=isCompact_Icc.exists_bound_of_continuousOn ((J i I).continuous.continuousOn (s:=Icc (0:ℝ) 1))
    refine ⟨|D|,abs_nonneg _,?_⟩
    intro t T
    have E:=HD t T;rw [Real.norm_eq_abs] at E
    exact E.trans (le_abs_self _)
  let C:ι→ℝ:=fun i=>if I:i∈s then Classical.choose (H i I) else 0
  have C0(i:ι) (I:i∈s):0≤C i:=by unfold C;rw [dif_pos I];exact (Classical.choose_spec (H i I)).1
  refine ⟨∑i∈s,C i,Finset.sum_nonneg C0,?_⟩
  intro t T φ
  unfold finiteAffineForce
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro i I
  have L:|j i t|≤C i:=by unfold C;rw [dif_pos I];exact (Classical.choose_spec (H i I)).2 t T
  rw [abs_mul]
  exact ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)).trans L

theorem finite_affine_source_integrable (s : Finset ι) (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    Integrable (fun x=>finiteAffineForce s n j x*measuredGraphHeight h x) diskMeasure := by
  obtain ⟨C,C0,A⟩:=finite_affine_source_bound s n j J
  obtain ⟨D,D0,B⟩:=H.uvCubic
  have M:Measurable (fun x=>finiteAffineForce s n j x*measuredGraphHeight h x):=
    (finite_affine_source_measured s n j J).mul H.measuredHeight
  apply (integrable_const (C*D)).mono' M.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have T:=Ioo_subset_Icc_self X
  have E:=B x.1 T x.2
  have V:x.1^3≤1:=pow_le_one₀ T.1 T.2
  have W:|h x.1 x.2|≤D:=E.trans ((mul_le_mul_of_nonneg_left V D0).trans_eq (mul_one _))
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (A x.1 T x.2) W (abs_nonneg _) C0

def correctedPhysicalHeight (h g : ℝ→ℝ→ℝ) (eps : ℝ) :=
  measuredGraphHeight (correctedGraph h g eps)
def correctedPhysicalR (h g : ℝ→ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  eps*(measuredGraphR h x+eps^2*measuredGraphR g x)
def correctedPhysicalA (h g : ℝ→ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) :=
  eps*(measuredGraphA h x+eps^2*measuredGraphA g x)

theorem finite_corrected_true_graph_jets {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (G : PhysicalFiniteGraph g) (eps : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    correctedPhysicalR h g eps (t,φ)=graphRadial (correctedGraph h g eps) t φ ∧
    correctedPhysicalA h g eps (t,φ)=graphAngular (correctedGraph h g eps) t φ := by
  unfold correctedPhysicalR correctedPhysicalA measuredGraphR measuredGraphA
  rw [physical_radial_derivative (H.jets.p0 t T φ) (G.jets.p0 t T φ),
    physical_angular_derivative (H.jets.q0 t T φ) (G.jets.q0 t T φ)]
  exact ⟨rfl,rfl⟩

theorem finite_corrected_uniform_trace {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (G : PhysicalFiniteGraph g) (eps : ℝ):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|correctedPhysicalHeight h g eps (t,φ)|≤C*t^3 := by
  obtain ⟨A,A0,A1⟩:=H.uvCubic
  obtain ⟨B,B0,B1⟩:=G.uvCubic
  refine ⟨|eps| * A+|eps^3| * B,by positivity,?_⟩
  intro t T φ
  unfold correctedPhysicalHeight measuredGraphHeight correctedGraph
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have D:=mul_le_mul_of_nonneg_left (A1 t T φ) (abs_nonneg eps)
  have E:=mul_le_mul_of_nonneg_left (B1 t T φ) (abs_nonneg (eps^3))
  exact (add_le_add D E).trans_eq (by ring)

def finiteGraphShapeEntropy (F : ℝ×ℝ→ℝ) (h g : ℝ→ℝ→ℝ) :=
  correctedShapeEntropy (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g)
    (affineSourceValue F h) (affineSourceValue F g)
def finiteGraphPhysicalEntropy (F : ℝ×ℝ→ℝ) (h g : ℝ→ℝ→ℝ) (eps p : ℝ) :=
  fullPhysicalArea p (correctedPhysicalHeight h g eps) (correctedPhysicalR h g eps) (correctedPhysicalA h g eps)/eps-
    2*π/(p*eps)+eps*affineSourceValue F h+eps^3*affineSourceValue F g

theorem actual_finite_graph_physical_entropy (F : ℝ×ℝ→ℝ) {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) {eps : ℝ} (P : 0<eps):
    Tendsto (finiteGraphPhysicalEntropy F h g eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+finiteGraphShapeEntropy F h g eps)) := by
  obtain ⟨C,C0,B⟩:=finite_corrected_uniform_trace H G eps
  have T:=uniform_log_radius_trace (h:=correctedPhysicalHeight h g eps) C0 B
  have M:Measurable (correctedPhysicalHeight h g eps):=by
    unfold correctedPhysicalHeight measuredGraphHeight correctedGraph
    exact (H.measuredHeight.const_mul eps).add (G.measuredHeight.const_mul (eps^3))
  have Q:=corrected_quad_integrable H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad eps
  have I:Integrable (fullQuad (correctedPhysicalR h g eps) (correctedPhysicalA h g eps)) diskMeasure:=by
    apply (Q.const_mul (eps^2)).congr
    filter_upwards [ae_actual_depth] with x X
    unfold fullQuad correctedPhysicalR correctedPhysicalA quadratic;ring
  have D:=actual_nonradial_physical_finite_part M T I
  have E:fullAreaDefect (correctedPhysicalR h g eps) (correctedPhysicalA h g eps) 1=
    correctedAreaDefect (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g) eps:=by
    unfold correctedAreaDefect fullAreaDefect correctedPhysicalR correctedPhysicalA;simp
  rw [E] at D
  have A:=((D.div_const eps).add_const (eps*affineSourceValue F h)).add_const (eps^3*affineSourceValue F g)
  have V0:-2*π/eps+finiteGraphShapeEntropy F h g eps=
    (-2*π+correctedAreaDefect (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g) eps)/eps+
    eps*affineSourceValue F h+eps^3*affineSourceValue F g:=by unfold finiteGraphShapeEntropy correctedShapeEntropy;ring
  rw [V0]
  apply A.congr
  intro p;unfold finiteGraphPhysicalEntropy;ring

#print axioms finite_affine_source_integrable
#print axioms actual_finite_graph_physical_entropy
end AdS4CFT3.DiskQES.Angular
