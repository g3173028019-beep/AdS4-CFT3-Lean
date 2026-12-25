import AdS4CFT3.VaidyaMembraneCriticalDepth
import AdS4CFT3.VaidyaMembraneIntegratedChart

/-!
# Depth elimination in the limiting membrane functional

The pointwise positive-depth maximizer is a measurable *field*, so
for a fixed macroscopic boundary graph the maximization can be carried
through the spatial integral exactly. This is not an assumption that
finite-scale HRT extremizers converge. The upper bound applies to
the large-scale limit of every regular fixed bulk graph admitted by
the previously derived two-dimensional area limit.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS4CFT3.VaidyaMembrane
open AdS4CFT3.VaidyaGeometry

theorem measurable_normal {α : Type*} [MeasurableSpace α] {u p : α→ℝ} (U : Measurable u) (P : Measurable p) :
    Measurable (fun s=>normalSpeed (u s) (p s)) := by unfold normalSpeed; fun_prop

theorem critical_measurable : Measurable criticalDepth := by unfold criticalDepth trappingRadius; fun_prop

namespace LargeChart

def velocity (C : LargeChart) (s : ℝ×ℝ) := normalSpeed (C.timeSlope s) (C.spaceSlope s)
def areaWeight (C : LargeChart) (b : ℝ) (s : ℝ×ℝ) := sqrt (1+(C.spaceSlope s)^2)/b^2
def selected (C : LargeChart) (s : ℝ×ℝ) := criticalDepth (C.velocity s)
def profileValue (C : LargeChart) (b : ℝ) (z : ℝ×ℝ→ℝ) (s : ℝ×ℝ) := C.areaWeight b s*localRate (z s) (C.velocity s)
def membraneValue (C : LargeChart) (b : ℝ) (s : ℝ×ℝ) := C.areaWeight b s*membraneTension (C.velocity s)
def admissible (C : LargeChart) (z : ℝ×ℝ→ℝ) := Measurable z ∧ ∀ᵐs ∂volume.restrict C.region,z s∈spacelikeDepths (C.velocity s)
def AreaSpectrum (C : LargeChart) (b : ℝ) := {I:ℝ | ∃z,C.admissible z ∧ I=∫s in C.region,C.profileValue b z s}

theorem velocity_measurable (C : LargeChart) : Measurable C.velocity := measurable_normal C.mTimeSlope C.mSpaceSlope

theorem picked_admissible (C : LargeChart) (H : ∀ᵐs ∂volume.restrict C.region,(C.velocity s)^2<1) :
    C.admissible C.selected := ⟨critical_measurable.comp C.velocity_measurable,H.mono (fun _ h=>critical_admissible h)⟩

theorem depth_value_bound (C : LargeChart) (b : ℝ) {z : ℝ×ℝ→ℝ} (A : C.admissible z)
    (V : ∀ᵐs ∂volume.restrict C.region,(C.velocity s)^2<1) :
    ∀ᵐs ∂volume.restrict C.region,0≤C.profileValue b z s ∧ C.profileValue b z s≤C.membraneValue b s := by
  filter_upwards [A.2,V] with s Q v
  have w : 0≤C.areaWeight b s := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  exact ⟨mul_nonneg w (div_nonneg (sqrt_nonneg _) (sq_nonneg _)),
    mul_le_mul_of_nonneg_left ((exact_local_plateau v).2 ⟨z s,Q,rfl⟩) w⟩

theorem regular_depth_integrable (C : LargeChart) (b : ℝ) {z : ℝ×ℝ→ℝ} (A : C.admissible z)
    (V : ∀ᵐs ∂volume.restrict C.region,(C.velocity s)^2<1) (I : IntegrableOn (C.membraneValue b) C.region) :
    IntegrableOn (C.profileValue b z) C.region := by
  have zM := A.1; have U := C.velocity_measurable; have P := C.mSpaceSlope
  have M : Measurable (C.profileValue b z) := by unfold profileValue areaWeight localRate; fun_prop
  apply I.mono' M.aestronglyMeasurable
  exact (C.depth_value_bound b A V).mono (fun s H=>by simpa only [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2)

theorem integrated_depth_optimum (C : LargeChart) (b : ℝ)
    (V : ∀ᵐs ∂volume.restrict C.region,(C.velocity s)^2<1) (I : IntegrableOn (C.membraneValue b) C.region) :
    IsGreatest (C.AreaSpectrum b) (∫s in C.region,C.membraneValue b s) := by
  refine ⟨⟨C.selected,C.picked_admissible V,rfl⟩,?_⟩
  rintro _ ⟨z,A,rfl⟩
  exact integral_mono_ae (C.regular_depth_integrable b A V I) I ((C.depth_value_bound b A V).mono (fun _ h=>h.2))

theorem chart_projection_value (C : LargeChart) (b : ℝ) (s : ℝ×ℝ) :
    C.effective b s=C.profileValue b (Function.uncurry C.Z) s := by
  unfold effective profileValue areaWeight velocity Function.uncurry; ring

theorem physical_limit_and_bound (C : LargeChart) {b : ℝ} (b0 : 0<b)
    (H : IntegrableOn (C.bound b) C.region)
    (V : ∀ᵐs ∂volume.restrict C.region,(C.velocity s)^2<1)
    (Z : ∀ᵐs ∂volume.restrict C.region,0≤(C.Z s.1 s.2)^3-1+(C.velocity s)^2)
    (I : IntegrableOn (C.membraneValue b) C.region) :
    Tendsto (fun K=>C.area K b/K^2) atTop (𝓝 (∫s in C.region,C.effective b s)) ∧
      (∫s in C.region,C.effective b s)≤∫s in C.region,C.membraneValue b s := by
  have A : C.admissible (Function.uncurry C.Z) := ⟨C.mDepth,by
    filter_upwards [ae_restrict_mem C.measurable,Z] with s h z
    exact ⟨C.depthPositive s h,z⟩⟩
  refine ⟨C.integrated_slab_limit b0 H,(C.integrated_depth_optimum b V I).2 ⟨_,A,?_⟩⟩
  exact integral_congr_ae (Eventually.of_forall (C.chart_projection_value b))

end LargeChart
#print axioms LargeChart.integrated_depth_optimum
#print axioms LargeChart.physical_limit_and_bound
end AdS4CFT3.VaidyaMembrane
