import AdS4CFT3.ABJM
import AdS4CFT3.Gravity
import AdS4CFT3.OrbitMetric

/-! # Genuine k-sheeted local metric quotient S⁷ → S⁷/Zₖ
This module uses the same ℓ² unit sphere and lens space as the volume
calculation. It uses the previously derived ABJM residual group and its
off-origin freeness. The downstairs distance is a constructed min over
deck transformations, compatible with the quotient topology.
-/

noncomputable section
namespace AdS4CFT3.LensCover
open AdS4CFT3.Gravity
local instance : MulAction Circle SevenSphere :=
  inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))

local instance (k : ℕ) [NeZero k] : Fintype (HopfGroup k) :=
  Fintype.ofEquiv (Multiplicative (ZMod k)) (ABJM.cyclicResidualEquiv k).toEquiv

theorem sphere_has_nonzero_coord (p : SevenSphere) : ∃ i : Fin 4, p.val i ≠ 0 := by
  by_contra! h
  have he : p.val = 0 := PiLp.ext h
  have hn := mem_sphere_zero_iff_norm.mp p.property
  rw [he,norm_zero] at hn
  norm_num at hn

theorem scalar_fixes_iff (k : ℕ) (g : HopfGroup k) (p : SevenSphere) : g • p = p ↔ g=1 := by
  constructor
  · intro h
    apply Subtype.ext
    apply ABJM.scalar_action_free_off_origin g.val (fun i : Fin 4 => p.val i) (sphere_has_nonzero_coord p)
    funext i; exact congrArg (fun q : SevenSphere => q.val i) h
  · rintro rfl; simp

local instance (k : ℕ) : IsCancelSMul (HopfGroup k) SevenSphere :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr (fun g p => (scalar_fixes_iff k g p).1)

theorem hopf_preserves_distance (k : ℕ) (g : HopfGroup k) (x y : SevenSphere) :
    dist (g • x) (g • y) = dist x y := by
  change dist ((g.val : ℂ) • x.val) ((g.val : ℂ) • y.val) = dist x.val y.val
  rw [dist_smul₀, Circle.norm_coe, one_mul]

local instance (k : ℕ) : IsIsometricSMul (HopfGroup k) SevenSphere :=
  ⟨fun g => isometry_iff_dist_eq.mpr (hopf_preserves_distance k g)⟩

local instance (k : ℕ) : ContinuousConstSMul (HopfGroup k) SevenSphere :=
  ⟨fun g => (isometry_iff_dist_eq.mpr (hopf_preserves_distance k g)).continuous⟩

local instance (k : ℕ) [NeZero k] : ProperlyDiscontinuousSMul (HopfGroup k) SevenSphere where
  finite_disjoint_inter_image _ _ := Set.toFinite _

def projection (k : ℕ) : SevenSphere → Lens k := Quotient.mk''

theorem lens_quotient_cover (k : ℕ) [NeZero k] :
    IsQuotientCoveringMap (projection k) (HopfGroup k) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := HopfGroup k) (E := SevenSphere)

theorem lens_cover (k : ℕ) [NeZero k] : IsCoveringMap (projection k) :=
  (lens_quotient_cover k).isCoveringMap

/-- Every fiber is identified as a Z/k-torsor once a lift is chosen. -/
def fiberCyclic (k : ℕ) [NeZero k] (q : Lens k) (x : (projection k) ⁻¹' {q}) :
    ((projection k) ⁻¹' {q}) ≃ ZMod k :=
  ((lens_quotient_cover k).fiberEquivGroup x).trans
    ((ABJM.cyclicResidualEquiv k).symm.toEquiv.trans Multiplicative.toAdd)

theorem lens_has_k_sheets (k : ℕ) [NeZero k] (q : Lens k) :
    Nat.card ((projection k) ⁻¹' {q}) = k := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep q
  rw [Nat.card_congr (fiberCyclic k q ⟨x,hx⟩), Nat.card_zmod]

/-- Canonical quotient chord-distance and the metric space inducing the
original quotient topology. Locally the metric equals upstairs distance. -/
def lensDist (k : ℕ) [NeZero k] : Lens k → Lens k → ℝ :=
  OrbitMetric.quotientDist (HopfGroup k) SevenSphere

@[instance_reducible] def lensMetric (k : ℕ) [NeZero k] : MetricSpace (Lens k) :=
  OrbitMetric.metricSpace (HopfGroup k) SevenSphere

theorem lens_distance_preserving_locally (k : ℕ) [NeZero k] (x : SevenSphere) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      lensDist k (projection k y) (projection k z) = dist y z :=
  OrbitMetric.local_distance_preserving (HopfGroup k) SevenSphere x

/-- The angular distance of the unit round sphere is the monotone chord
transform 2 asin(chord/2); using that same transform downstairs preserves
round angles locally. No equality of unrelated global distances is implied. -/
def lensAngle (k : ℕ) [NeZero k] (q q' : Lens k) : ℝ := 2*Real.arcsin (lensDist k q q'/2)
def sphereAngle (p p' : SevenSphere) : ℝ := 2*Real.arcsin (dist p p'/2)

theorem lens_angle_preserving_locally (k : ℕ) [NeZero k] (x : SevenSphere) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
      lensAngle k (projection k y) (projection k z) = sphereAngle y z := by
  obtain ⟨r,hr,h⟩ := lens_distance_preserving_locally k x
  exact ⟨r,hr,fun y hy z hz => by rw [lensAngle,sphereAngle,h y hy z hz]⟩

end AdS4CFT3.LensCover
