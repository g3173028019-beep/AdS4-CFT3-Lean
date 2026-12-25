import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The actual radial angular measure is natural under real linear isometries,
including orientation reversing ones and isometries between different models
of the ambient Hilbert space. -/
noncomputable section
namespace AdS4CFT3.SphereInvariance
open MeasureTheory Set
open scoped Pointwise
abbrev S (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0:E) 1
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def onSphere (A : E ≃ₗᵢ[ℝ] F) : S E ≃ₜ S F where
  toFun x := ⟨A x.val,mem_sphere_zero_iff_norm.mpr ((A.norm_map x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  invFun y := ⟨A.symm y.val,mem_sphere_zero_iff_norm.mpr ((A.symm.norm_map y.val).trans (mem_sphere_zero_iff_norm.mp y.property))⟩
  left_inv x := Subtype.ext (A.symm_apply_apply x.val)
  right_inv y := Subtype.ext (A.apply_symm_apply y.val)
  continuous_toFun := (A.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (A.symm.continuous.comp continuous_subtypeVal).subtype_mk _

def cone (s : Set (S E)) : Set E := Ioo (0:ℝ) 1 • ((↑) '' s)

theorem cone_image (A : E ≃ₗᵢ[ℝ] F) (s : Set (S E)) : cone (onSphere A '' s) = A '' cone s := by
  ext v;constructor
  · rintro hv;obtain ⟨t,ht,_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩ := Set.mem_smul.mp hv
    exact ⟨t • p.val,Set.mem_smul.mpr ⟨t,ht,p.val,⟨p,hp,rfl⟩,rfl⟩,A.map_smul t p.val⟩
  · rintro ⟨_,hv,rfl⟩;obtain ⟨t,ht,_,⟨p,hp,rfl⟩,rfl⟩ := Set.mem_smul.mp hv
    exact Set.mem_smul.mpr ⟨t,ht,A p.val,⟨onSphere A p,⟨p,hp,rfl⟩,rfl⟩,(A.map_smul t p.val).symm⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem sphere_image (A : E ≃ₗᵢ[ℝ] F) {s : Set (S E)} (hs : MeasurableSet s) :
    (volume : Measure F).toSphere (onSphere A '' s) = (volume : Measure E).toSphere s := by
  rw [Measure.toSphere_apply' _ ((onSphere A).measurableEmbedding.measurableSet_image' hs),
    Measure.toSphere_apply' _ hs]
  change _ * volume (cone (onSphere A '' s)) = _ * volume (cone s)
  rw [cone_image, A.toLinearEquiv.finrank_eq]
  congr 1
  have h := A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding (A '' cone s)
  simpa only [Set.preimage_image_eq _ A.injective] using h.symm

theorem angular_preserving (A : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (onSphere A) (volume : Measure E).toSphere (volume : Measure F).toSphere := by
  refine ⟨(onSphere A).measurable,?_⟩;ext s hs
  rw [Measure.map_apply (onSphere A).measurable hs]
  have h := sphere_image A ((onSphere A).measurable hs)
  simpa only [Set.image_preimage_eq _ (onSphere A).surjective] using h.symm

end AdS4CFT3.SphereInvariance
