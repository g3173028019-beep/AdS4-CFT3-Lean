import AdS4CFT3.DiskQESAngularFinitePhysicalEntropy

/-!
# Honest linear closure of the physical finite-energy graph space

The feedback-generated Jacobi correction and the geometric
cubic correction are separate physical graphs. Their sum
must still satisfy true second spatial derivative jets,
actual finite measured energy and uniform UV cubic trace.
The graph-space closure here proves those properties and
literal Jacobi linearity without imposing a common modal
representation or a pointwise bound on the generated
correction's weighted energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def sumPhysicalGraph (h g : ℝ→ℝ→ℝ) (t φ : ℝ) := h t φ+g t φ
def scalePhysicalGraph (c : ℝ) (h : ℝ→ℝ→ℝ) (t φ : ℝ) := c*h t φ

theorem graph_radial_add {h g : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (G : InteriorGraphJets g)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (sumPhysicalGraph h g) t φ=graphRadial h t φ+graphRadial g t φ :=
  ((H.p0 t T φ).hasDerivAt.fun_add (G.p0 t T φ).hasDerivAt).deriv

theorem graph_angular_add {h g : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (G : InteriorGraphJets g)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphAngular (sumPhysicalGraph h g) t φ=graphAngular h t φ+graphAngular g t φ :=
  ((H.q0 t T φ).hasDerivAt.fun_add (G.q0 t T φ).hasDerivAt).deriv

theorem graph_jets_add {h g : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (G : InteriorGraphJets g):
    InteriorGraphJets (sumPhysicalGraph h g) := by
  constructor
  · intro t T φ;exact (H.p0 t T φ).add (G.p0 t T φ)
  · intro t T φ;exact (H.q0 t T φ).add (G.q0 t T φ)
  · intro t T φ
    apply ((H.pt t T φ).add (G.pt t T φ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using graph_radial_add H G X φ
  · intro t T φ
    apply ((H.qt t T φ).add (G.qt t T φ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using graph_angular_add H G X φ
  · intro t T φ
    apply ((H.pφ t T φ).add (G.pφ t T φ)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>graph_radial_add H G T x
  · intro t T φ
    apply ((H.qφ t T φ).add (G.qφ t T φ)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>graph_angular_add H G T x

theorem graph_radial_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (scalePhysicalGraph c h) t φ=c*graphRadial h t φ :=
  ((H.p0 t T φ).hasDerivAt.const_mul c).deriv

theorem graph_angular_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphAngular (scalePhysicalGraph c h) t φ=c*graphAngular h t φ :=
  ((H.q0 t T φ).hasDerivAt.const_mul c).deriv

theorem graph_jets_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h):
    InteriorGraphJets (scalePhysicalGraph c h) := by
  constructor
  · intro t T φ;exact (H.p0 t T φ).const_mul c
  · intro t T φ;exact (H.q0 t T φ).const_mul c
  · intro t T φ
    apply ((H.pt t T φ).const_mul c).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using graph_radial_scale c H X φ
  · intro t T φ
    apply ((H.qt t T φ).const_mul c).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using graph_angular_scale c H X φ
  · intro t T φ
    apply ((H.pφ t T φ).const_mul c).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>graph_radial_scale c H T x
  · intro t T φ
    apply ((H.qφ t T φ).const_mul c).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>graph_angular_scale c H T x

theorem physical_graph_add {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    PhysicalFiniteGraph (sumPhysicalGraph h g) := by
  have R:(fun x=>measuredGraphR (sumPhysicalGraph h g) x)=ᵐ[diskMeasure]
      fun x=>measuredGraphR h x+measuredGraphR g x:=by
    filter_upwards [ae_actual_depth] with x X using graph_radial_add H.jets G.jets X x.2
  have A:(fun x=>measuredGraphA (sumPhysicalGraph h g) x)=ᵐ[diskMeasure]
      fun x=>measuredGraphA h x+measuredGraphA g x:=by
    filter_upwards [ae_actual_depth] with x X using graph_angular_add H.jets G.jets X x.2
  refine ⟨graph_jets_add H.jets G.jets,H.measuredHeight.add G.measuredHeight,
    (H.measuredR.add G.measuredR).congr (Filter.EventuallyEq.symm R),(H.measuredA.add G.measuredA).congr (Filter.EventuallyEq.symm A),?_,?_⟩
  · apply (corrected_quad_integrable H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad 1).congr
    filter_upwards [R,A] with x X Y
    unfold fullQuad;rw [X,Y];simp
  · obtain ⟨C,C0,HC⟩:=H.uvCubic
    obtain ⟨D,D0,HD⟩:=G.uvCubic
    refine ⟨C+D,by positivity,?_⟩
    intro t T φ
    unfold sumPhysicalGraph
    exact (abs_add_le _ _).trans ((add_le_add (HC t T φ) (HD t T φ)).trans_eq (by ring))

theorem physical_graph_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    PhysicalFiniteGraph (scalePhysicalGraph c h) := by
  have R:(fun x=>measuredGraphR (scalePhysicalGraph c h) x)=ᵐ[diskMeasure]
      fun x=>c*measuredGraphR h x:=by
    filter_upwards [ae_actual_depth] with x X using graph_radial_scale c H.jets X x.2
  have A:(fun x=>measuredGraphA (scalePhysicalGraph c h) x)=ᵐ[diskMeasure]
      fun x=>c*measuredGraphA h x:=by
    filter_upwards [ae_actual_depth] with x X using graph_angular_scale c H.jets X x.2
  refine ⟨graph_jets_scale c H.jets,H.measuredHeight.const_mul c,
    (H.measuredR.const_mul c).congr (Filter.EventuallyEq.symm R),(H.measuredA.const_mul c).congr (Filter.EventuallyEq.symm A),?_,?_⟩
  · apply (H.finiteQuad.const_mul (c^2)).congr
    filter_upwards [R,A] with x X Y
    unfold fullQuad quadratic;rw [X,Y];ring
  · obtain ⟨C,C0,HC⟩:=H.uvCubic
    refine ⟨|c| * C,by positivity,?_⟩
    intro t T φ;unfold scalePhysicalGraph;rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (HC t T φ) (abs_nonneg c)).trans_eq (by ring)

theorem physical_graph_jacobi_add {h g : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (G : InteriorGraphJets g)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (sumPhysicalGraph h g) t φ=jacobiPDE h t φ+jacobiPDE g t φ := by
  rw [jacobi_divergence,jacobi_divergence,jacobi_divergence]
  have A:=((linear_radial_diff H T φ).hasDerivAt.fun_add (linear_radial_diff G T φ).hasDerivAt)
  have B:=((linear_angular_diff H T φ).hasDerivAt.fun_add (linear_angular_diff G T φ).hasDerivAt)
  have D:HasDerivAt (fun x=>linearRadial (sumPhysicalGraph h g) x φ)
      (deriv (fun x=>linearRadial h x φ) t+deriv (fun x=>linearRadial g x φ) t) t:=by
    apply A.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold linearRadial;rw [graph_radial_add H G X φ];ring
  have E:HasDerivAt (linearAngular (sumPhysicalGraph h g) t)
      (deriv (linearAngular h t) φ+deriv (linearAngular g t) φ) φ:=by
    apply B.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>by unfold linearAngular;rw [graph_angular_add H G T x];ring
  rw [D.deriv,E.deriv];ring

#print axioms physical_graph_add
#print axioms physical_graph_scale
#print axioms physical_graph_jacobi_add
end AdS4CFT3.DiskQES.Angular
