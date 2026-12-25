import AdS4CFT3.DiskQESAngularInfiniteQuarticEntropy

/-!
# Bounded actual cubic geometric weak source on physical trials

The cubic area-current correction has variational work
∫ t² Q(h) C(h,g), where C is the true quadratic cross
density. For every finite-energy physical test g this is
an integrable function if Q(h) is globally bounded on the
physical chart. A weighted Young estimate controls it by
B(δ Q(h)+Q(g)/δ), so the cubic force is energy-continuous.
This is the genuine weak source for higher-order QES;
no unsupported integration by parts at the singular
physical endpoints or formal third-order series is needed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def cubicGraphWeakDensity (h g : ℝ→ℝ→ℝ) (x : ℝ×ℝ) :=
  x.1^2*fullQuad (measuredGraphR h) (measuredGraphA h) x*
    fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g) x

def cubicGraphWeakWork (h g : ℝ→ℝ→ℝ) :=∫x,cubicGraphWeakDensity h g x ∂diskMeasure

theorem cubic_weak_density_bound {h g : ℝ→ℝ→ℝ} {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    ‖cubicGraphWeakDensity h g x‖≤B*‖fullCross (measuredGraphR h) (measuredGraphA h)
      (measuredGraphR g) (measuredGraphA g) x‖ := by
  have Q0:0≤fullQuad (measuredGraphR h) (measuredGraphA h) x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  have S:0≤x.1^2:=sq_nonneg _
  have T:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
  unfold cubicGraphWeakDensity
  rw [norm_mul,norm_mul,Real.norm_of_nonneg S,Real.norm_of_nonneg Q0]
  have L:x.1^2*fullQuad (measuredGraphR h) (measuredGraphA h) x≤B:=
    (mul_le_mul T (D x X) Q0 zero_le_one).trans_eq (one_mul _)
  exact mul_le_mul_of_nonneg_right L (norm_nonneg _)

theorem cubic_weak_work_integrable {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) {B : ℝ}
    (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    Integrable (cubicGraphWeakDensity h g) diskMeasure := by
  have I:=full_cross_integrable H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad
  have M:AEMeasurable (cubicGraphWeakDensity h g) diskMeasure:=
    ((measurable_fst.aemeasurable.pow_const 2).mul H.finiteQuad.aemeasurable).mul I.aemeasurable
  apply (I.norm.const_mul B).mono' M.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  exact cubic_weak_density_bound B0 D X

theorem cubic_weak_work_weighted_young {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) {B : ℝ}
    (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {δ : ℝ} (δ0 : 0<δ):
    |cubicGraphWeakWork h g|≤B*(δ*graphQuadValue h+graphQuadValue g/δ) := by
  have I:=cubic_weak_work_integrable H G B0 D
  let Qh:=fullQuad (measuredGraphR h) (measuredGraphA h)
  let Qg:=fullQuad (measuredGraphR g) (measuredGraphA g)
  let C:=fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g)
  let F:=fun x=>B*(δ*Qh x+Qg x/δ)
  have J:Integrable F diskMeasure:=((H.finiteQuad.const_mul δ).add (G.finiteQuad.div_const δ)).const_mul B
  have E:(∫x,‖cubicGraphWeakDensity h g x‖ ∂diskMeasure)≤∫x,F x ∂diskMeasure:=by
    apply integral_mono_ae I.norm J
    filter_upwards [ae_actual_depth] with x X
    have A:=cubic_weak_density_bound (g:=g) B0 D X
    have W:‖C x‖≤δ*Qh x+Qg x/δ:=by
      unfold C Qh Qg fullCross fullQuad
      rw [Real.norm_eq_abs];exact cross_density_weighted_young X δ0 _ _ _ _
    exact A.trans (mul_le_mul_of_nonneg_left W B0)
  have V:‖∫x,cubicGraphWeakDensity h g x ∂diskMeasure‖≤∫x,‖cubicGraphWeakDensity h g x‖ ∂diskMeasure:=norm_integral_le_integral_norm _
  unfold cubicGraphWeakWork graphQuadValue
  rw [←Real.norm_eq_abs]
  have A:=integral_add (H.finiteQuad.const_mul δ) (G.finiteQuad.div_const δ)
  have M:(∫x,F x ∂diskMeasure)=B*(δ*(∫x,Qh x ∂diskMeasure)+(∫x,Qg x ∂diskMeasure)/δ):=by
    unfold F;rw [integral_const_mul,integral_add (H.finiteQuad.const_mul δ) (G.finiteQuad.div_const δ),integral_const_mul,integral_div]
  exact V.trans (E.trans_eq M)

theorem cubic_weak_work_self {h : ℝ→ℝ→ℝ}:
    cubicGraphWeakWork h h=4*graphQuarticValue h := by
  unfold cubicGraphWeakWork graphQuarticValue
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  unfold cubicGraphWeakDensity fullCross fullQuad fullQuartic
  rw [actual_quad_quartic_relation X _ _]
  unfold quadratic crossDensity;ring

theorem infinite_cubic_weak_force_contract {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) {δ : ℝ} (δ0 : 0<δ):
    let h:=infiniteClosedGraph n α j
    Integrable (cubicGraphWeakDensity h g) diskMeasure ∧
      (|cubicGraphWeakWork h g| ≤ infinitePhysicalEnergySup a b c M*(δ*graphQuadValue h+graphQuadValue g/δ)) := by
  dsimp only
  have H0:=infinite_closed_graph_physical H.smooth α O
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  exact ⟨cubic_weak_work_integrable H0 G B (fun x X=>actual_infinite_quad_uniform_bound H α X),
    cubic_weak_work_weighted_young H0 G B (fun x X=>actual_infinite_quad_uniform_bound H α X) δ0⟩

#print axioms cubic_weak_work_self
#print axioms infinite_cubic_weak_force_contract
end AdS4CFT3.DiskQES.Angular
