import AdS4CFT3.LensCover
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Descending the round spherical area through a free finite covering
For the very lens quotient used by the gravity normalization, the normalized
pushforward is locally the upstairs spherical area on each injective sheet.
The proof uses all k disjoint isometric lifts and is not a total-volume
calculation. The upstairs area is the radial angular measure of R⁸.
-/
noncomputable section
namespace AdS4CFT3.LensArea
open MeasureTheory Set AdS4CFT3.Gravity AdS4CFT3.LensCover
open scoped Pointwise ENNReal
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))

local instance (k : ℕ) [NeZero k] : Fintype (HopfGroup k) :=
  Fintype.ofEquiv (Multiplicative (ZMod k)) (ABJM.cyclicResidualEquiv k).toEquiv

local instance (k : ℕ) : ContinuousConstSMul (HopfGroup k) SevenSphere :=
  ⟨fun g => (isometry_iff_dist_eq.mpr (hopf_preserves_distance k g)).continuous⟩

local instance (k : ℕ) : IsCancelSMul (HopfGroup k) SevenSphere :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr (fun g p => (scalar_fixes_iff k g p).1)

def phaseIso (z : Circle) : Transverse ≃ₗᵢ[ℝ] Transverse where
  toLinearEquiv := (LinearEquiv.smulOfUnit (M := Transverse) (Circle.toUnits z)).restrictScalars ℝ
  norm_map' x := by
    change ‖(z : ℂ) • x‖ = ‖x‖
    rw [norm_smul, Circle.norm_coe, one_mul]

theorem volume_phase_image (z : Circle) (s : Set Transverse) : volume (phaseIso z '' s) = volume s := by
  have h := (phaseIso z).measurePreserving.measure_preimage_emb
    (phaseIso z).toHomeomorph.measurableEmbedding (phaseIso z '' s)
  simpa only [Set.preimage_image_eq _ (phaseIso z).injective] using h.symm

def cone (s : Set SevenSphere) : Set Transverse := Set.Ioo (0 : ℝ) 1 • ((↑) '' s)

theorem cone_phase (k : ℕ) (g : HopfGroup k) (s : Set SevenSphere) :
    cone ((fun p : SevenSphere => g • p) '' s) = phaseIso g.val '' cone s := by
  ext v
  constructor
  · intro hv
    obtain ⟨t,ht,_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩ := Set.mem_smul.mp hv
    exact ⟨t • p.val, Set.mem_smul.mpr ⟨t,ht,p.val,⟨p,hp,rfl⟩,rfl⟩, (phaseIso g.val).map_smul t p.val⟩
  · rintro ⟨_,hv,rfl⟩
    obtain ⟨t,ht,_,⟨p,hp,rfl⟩,rfl⟩ := Set.mem_smul.mp hv
    exact Set.mem_smul.mpr ⟨t,ht,(g • p).val,⟨g • p,⟨p,hp,rfl⟩,rfl⟩,((phaseIso g.val).map_smul t p.val).symm⟩

theorem phase_image_measurable (k : ℕ) (g : HopfGroup k) {s : Set SevenSphere}
    (hs : MeasurableSet s) : MeasurableSet ((fun p => g • p) '' s) :=
  (Homeomorph.smul (α := SevenSphere) g).measurableEmbedding.measurableSet_image' hs

/-- An independent invariance proof for the actual angular measure via radial cones. -/
theorem area_phase_image (k : ℕ) (g : HopfGroup k) {s : Set SevenSphere} (hs : MeasurableSet s) :
    sphereAngular ((fun p => g • p) '' s) = sphereAngular s := by
  unfold sphereAngular
  rw [Measure.toSphere_apply' _ (phase_image_measurable k g hs), Measure.toSphere_apply' _ hs]
  change _ * volume (cone _) = _ * volume (cone s)
  rw [cone_phase, volume_phase_image]

theorem translates_disjoint (k : ℕ) {s : Set SevenSphere} (hin : Set.InjOn (projection k) s) :
    Pairwise (fun g h : HopfGroup k =>
      Disjoint ((fun p => g • p) '' s) ((fun p => h • p) '' s)) := by
  intro g h hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
  have hqx : projection k (g • x) = projection k x := Quotient.sound ⟨g,rfl⟩
  have hqy : projection k (h • y) = projection k y := Quotient.sound ⟨h,rfl⟩
  have hyx : y = x := hin hy hx (hqy.symm.trans ((congrArg (projection k) heq).trans hqx))
  subst y
  exact hne (IsCancelSMul.right_cancel g h x heq.symm)

theorem card_hopf (k : ℕ) [NeZero k] : Fintype.card (HopfGroup k) = k := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr ((ABJM.cyclicResidualEquiv k).symm.toEquiv.trans Multiplicative.toAdd),
    Nat.card_zmod]

/-- Covering-normalized pushforward equals round area on every measurable injective sheet. -/
theorem lensMeasure_on_sheet (k : ℕ) [NeZero k] {s : Set SevenSphere} (hs : MeasurableSet s)
    (hin : Set.InjOn (projection k) s) : lensMeasure k (projection k '' s) = sphereAngular s := by
  let trans (g : HopfGroup k) := (fun p : SevenSphere => g • p) '' s
  have hpre : (projection k) ⁻¹' ((projection k) '' s) = ⋃ g, trans g :=
    MulAction.quotient_preimage_image_eq_union_mul (G := HopfGroup k) s
  have ht (g) : MeasurableSet (trans g) := phase_image_measurable k g hs
  have hm : MeasurableSet ((projection k) '' s) := measurableSet_quotient.mpr (by
    change MeasurableSet ((projection k) ⁻¹' ((projection k) '' s)); rw [hpre]; exact .iUnion ht)
  unfold lensMeasure
  rw [smul_apply,Measure.map_apply measurable_quotient_mk'' hm]
  change (k : ℝ≥0∞)⁻¹ * sphereAngular ((projection k) ⁻¹' ((projection k) '' s)) = _
  rw [hpre,measure_iUnion (translates_disjoint k hin) ht, tsum_fintype]
  simp only [area_phase_image k _ hs,Finset.sum_const, Finset.card_univ,card_hopf k,nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne k) (by simp), one_mul]

/-- At each point an open ball is both a metric chart for the quotient and a
measure-preserving sheet, with equality for *every* measurable subset. -/
theorem locally_distance_and_area_preserving (k : ℕ) [NeZero k] (x : SevenSphere) :
    ∃ r : ℝ, 0 < r ∧ (∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      lensDist k (projection k y) (projection k z) = dist y z) ∧
      ∀ s ⊆ Metric.ball x r, MeasurableSet s → lensMeasure k (projection k '' s) = sphereAngular s := by
  obtain ⟨r,hr,hd⟩ := lens_distance_preserving_locally k x
  refine ⟨r,hr,hd,fun s hs hm => lensMeasure_on_sheet k hm ?_⟩
  intro a ha b hb hab
  have haa := hd a (hs ha) a (hs ha); have hab' := hd a (hs ha) b (hs hb)
  rw [← hab,haa,dist_self] at hab'
  exact dist_eq_zero.mp hab'.symm

end AdS4CFT3.LensArea
