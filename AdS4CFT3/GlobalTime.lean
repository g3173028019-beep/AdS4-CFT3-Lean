import AdS4CFT3.Geometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Global time and the Lorentzian conformal boundary
The quadric has circular time; the physical spacetime with unwrapped time
lives on its simply connected cover. We prove these are different spaces.
-/

noncomputable section

namespace AdS4CFT3.Geometry.GlobalTime
open Geometry.Global
abbrev Spatial := Fin 3 → ℝ

/-- Coordinate sphere model uses the Euclidean sum of squares, not the Pi norm. -/
def normSq3 (x : Spatial) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
def toradius (R : ℝ) (x : Spatial) := Real.sqrt (R ^ 2 + normSq3 x)
def xyz (X : Ambient) : Spatial := ![X 2, X 3, X 4]

theorem toradius_pos (R : ℝ) (hR : 0 < R) (x : Spatial) : 0 < toradius R x := by
  apply Real.sqrt_pos.mpr; unfold normSq3; positivity

theorem toradius_sq (R : ℝ) (x : Spatial) : toradius R x ^ 2 = R ^ 2 + normSq3 x := by
  apply Real.sq_sqrt; unfold normSq3; positivity

theorem quad_time_sq (R : ℝ) (X : Quadric R) :
    X.val 0 ^ 2 + X.val 1 ^ 2 = toradius R (xyz X.val) ^ 2 := by
  rw [toradius_sq]
  have h := X.property
  simp [B] at h; simp [xyz, normSq3]; linarith only [h]

def clockOf (R : ℝ) (hR : 0 < R) (X : Quadric R) : Circle :=
  ⟨⟨X.val 0 / toradius R (xyz X.val), X.val 1 / toradius R (xyz X.val)⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ))).mp
    rw [← Complex.normSq_eq_norm_sq]
    change (X.val 0 / toradius R (xyz X.val)) * (X.val 0 / toradius R (xyz X.val)) +
      (X.val 1 / toradius R (xyz X.val)) * (X.val 1 / toradius R (xyz X.val)) = _
    have hn := (toradius_pos R hR (xyz X.val)).ne'
    field_simp; nlinarith only [quad_time_sq R X]⟩

def globalPoint (R : ℝ) (c : Circle) (x : Spatial) : Quadric R :=
  ⟨![toradius R x * (c : ℂ).re, toradius R x * (c : ℂ).im, x 0, x 1, x 2], by
    have hc := c.normSq_coe
    change (c:ℂ).re * (c:ℂ).re + (c:ℂ).im * (c:ℂ).im = 1 at hc
    have hn := toradius_sq R x
    unfold normSq3 at hn
    simp [B]
    linear_combination -((toradius R x)^2) * hc - hn⟩

theorem xyz_globalPoint (R : ℝ) (c : Circle) (x : Spatial) :
    xyz (globalPoint R c x).val = x := by ext i; fin_cases i <;> rfl

theorem clock_globalPoint (R : ℝ) (hR : 0 < R) (c : Circle) (x : Spatial) :
    clockOf R hR (globalPoint R c x) = c := by
  apply Subtype.ext; apply Complex.ext
  · change (globalPoint R c x).val 0 / toradius R (xyz (globalPoint R c x).val) = _
    rw [xyz_globalPoint]; change toradius R x * _ / _ = _
    field_simp [(toradius_pos R hR x).ne']
  · change (globalPoint R c x).val 1 / toradius R (xyz (globalPoint R c x).val) = _
    rw [xyz_globalPoint]; change toradius R x * _ / _ = _
    field_simp [(toradius_pos R hR x).ne']

theorem globalPoint_clock (R : ℝ) (hR : 0 < R) (X : Quadric R) :
    globalPoint R (clockOf R hR X) (xyz X.val) = X := by
  apply Subtype.ext; ext i
  fin_cases i <;> simp [globalPoint, clockOf, xyz] <;>
    field_simp [(toradius_pos R hR ![X.val 2, X.val 3, X.val 4]).ne']

instance (R : ℝ) : TopologicalSpace (Quadric R) := inferInstanceAs
  (TopologicalSpace {X : Ambient // B X X = -R^2})

/-- Global topology of the hyperboloid: S¹×ℝ³, without an antipodal
identification. The phase normalizes the two timelike components. -/
def globalCoordinates (R : ℝ) (hR : 0 < R) : Quadric R ≃ₜ Circle × Spatial where
  toFun X := (clockOf R hR X, xyz X.val)
  invFun p := globalPoint R p.1 p.2
  left_inv := globalPoint_clock R hR
  right_inv p := Prod.ext (clock_globalPoint R hR p.1 p.2) (xyz_globalPoint R p.1 p.2)
  continuous_toFun := by
    have hi (i : Fin 5) : Continuous (fun X : Quadric R => X.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    have hr : Continuous (fun X : Quadric R => toradius R (xyz X.val)) := by
      simp [toradius, normSq3, xyz]
      exact Real.continuous_sqrt.comp (continuous_const.add
        ((((hi 2).pow 2).add ((hi 3).pow 2)).add ((hi 4).pow 2)))
    have hD (i : Fin 5) := (hi i).div hr (fun X => (toradius_pos R hR (xyz X.val)).ne')
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      simp only [Complex.mk_eq_add_mul_I]
      exact (Complex.continuous_ofReal.comp (hD 0)).add
        ((Complex.continuous_ofReal.comp (hD 1)).mul continuous_const)
    · apply continuous_pi; intro i; fin_cases i <;> simp [xyz] <;> apply hi
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi; intro i; fin_cases i <;> simp [toradius, normSq3] <;> fun_prop

/-- The unwrapping map onto actual hyperboloid points. -/
def globalProjection (R : ℝ) (u : ℝ × Spatial) : Quadric R :=
  globalPoint R (Circle.exp u.1) u.2

theorem globalProjection_fiber (R : ℝ) (hR : 0 < R) (u v : ℝ × Spatial) :
    globalProjection R u = globalProjection R v ↔
      (∃ n : ℤ, u.1 = v.1 + (n:ℝ) * (2 * Real.pi)) ∧ u.2 = v.2 := by
  rw [← (globalCoordinates R hR).injective.eq_iff]
  change (clockOf R hR (globalPoint R _ _), xyz (globalPoint R _ _).val) =
    (clockOf R hR (globalPoint R _ _), xyz (globalPoint R _ _).val) ↔ _
  simp only [clock_globalPoint, xyz_globalPoint, Prod.mk.injEq, Circle.exp_eq_exp]

theorem globalProjection_surjective (R : ℝ) (hR : 0 < R) : Function.Surjective (globalProjection R) := by
  intro X
  obtain ⟨t, ht⟩ := Circle.exp_surjective (clockOf R hR X)
  exact ⟨(t, xyz X.val), by change globalPoint R (Circle.exp t) _ = _; rw [ht, globalPoint_clock]⟩


private def splitFst {X : Type*} [TopologicalSpace X] (s : Set X) (Z : Type*) [TopologicalSpace Z] :
    (Prod.fst ⁻¹' s : Set (X × Z)) ≃ₜ s × Z where
  toFun a := (⟨a.val.1, a.property⟩, a.val.2)
  invFun a := ⟨(a.1.val, a.2), a.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def swapLast (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    ((X × Y) × Z) ≃ₜ ((X × Z) × Y) where
  toFun a := ((a.1.1, a.2), a.1.2)
  invFun a := ((a.1.1, a.2), a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Taking the product of a covering map with the identity preserves even
coverings: take the same sheet index and cross each open chart with Z. -/
theorem covering_prod_id {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsCoveringMap f) (Z : Type*) [TopologicalSpace Z] :
    IsCoveringMap (fun p : X × Z => (f p.1, p.2)) := by
  intro p
  let I := f ⁻¹' {p.1}
  obtain ⟨hd, U, hpU, hU, hfU, H, hH⟩ := hf p.1
  let E := (splitFst (f ⁻¹' U) Z).trans <| (H.prodCongr (Homeomorph.refl Z)).trans <|
    (swapLast U I Z).trans <| (splitFst U Z).symm.prodCongr (Homeomorph.refl I)
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
  refine ⟨hd, Prod.fst ⁻¹' U, hpU, hU.preimage continuous_fst, hfU.preimage continuous_fst, E, ?_⟩
  intro a; exact Prod.ext (hH ⟨a.val.1, a.property⟩) rfl

theorem globalProjection_covering (R : ℝ) (hR : 0 < R) : IsCoveringMap (globalProjection R) :=
  (covering_prod_id Circle.exp Circle.isCoveringMap_exp Spatial).homeomorph_comp (globalCoordinates R hR).symm

/-- Covering projection with contractible, hence simply connected, total
space. This is the topological universal cover of the quadric, not just a
formal relabeling t∈ℝ. -/
theorem hyperboloid_universal_cover (R : ℝ) (hR : 0 < R) :
    IsCoveringMap (globalProjection R) ∧ Function.Surjective (globalProjection R) ∧
      SimplyConnectedSpace (ℝ × Spatial) :=
  ⟨globalProjection_covering R hR, globalProjection_surjective R hR, inferInstance⟩

/-- The spatial tangent pairing in the Euclidean three-plane. Tangents to
unit S² satisfy x·v=0; the formula itself also applies to any ambient v,w. -/
def spatialDot (v w : Spatial) : ℝ := v 0*w 0 + v 1*w 1 + v 2*w 2

def compactSlice (s t : ℝ) (n : Spatial) : Ambient :=
  ![(1+s^2)*Real.cos t, (1+s^2)*Real.sin t, (1-s^2)*n 0, (1-s^2)*n 1, (1-s^2)*n 2]

theorem compactSlice_is_radial (s t : ℝ) (n : UnitSpace) :
    compactSlice s t n.val = Global.compactRadial s
      ((cylinderProduct).symm (⟨![Real.cos t, Real.sin t], by simp⟩, n)) := rfl

def sliceVelocity (s t a : ℝ) (v : Spatial) : Ambient :=
  ![(1+s^2)*(-(Real.sin t)*a), (1+s^2)*(Real.cos t*a),
    (1-s^2)*v 0, (1-s^2)*v 1, (1-s^2)*v 2]

/-- Velocity of an actual t,n curve with n taking its values in the sphere. -/
theorem sliceVelocity_is_derivative (s t a : ℝ) (n : ℝ → UnitSpace) (v : Spatial)
    (hv : HasDerivAt (fun u => (n u).val) v 0) :
    HasDerivAt (fun u : ℝ => compactSlice s (t + u*a) (n u).val) (sliceVelocity s t a v) 0 := by
  have ht : HasDerivAt (fun u : ℝ => t + u*a) a 0 := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) t) ((hasDerivAt_id' (0 : ℝ)).mul_const a)
  have hc := (Real.hasDerivAt_cos t).comp_of_eq 0 ht (by simp)
  have hs := (Real.hasDerivAt_sin t).comp_of_eq 0 ht (by simp)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [compactSlice, sliceVelocity, Function.comp_def] using hc.const_mul (1+s^2)
  · simpa [compactSlice, sliceVelocity, Function.comp_def] using hs.const_mul (1+s^2)
  · simpa [compactSlice, sliceVelocity] using (hasDerivAt_pi.mp hv 0).const_mul (1-s^2)
  · simpa [compactSlice, sliceVelocity] using (hasDerivAt_pi.mp hv 1).const_mul (1-s^2)
  · simpa [compactSlice, sliceVelocity] using (hasDerivAt_pi.mp hv 2).const_mul (1-s^2)

theorem compactSlice_metric (s t a b : ℝ) (v w : Spatial) :
    B (sliceVelocity s t a v) (sliceVelocity s t b w) =
    -(1+s^2)^2*(a*b) + (1-s^2)^2*spatialDot v w := by
  simp [B, sliceVelocity, spatialDot]
  linear_combination -((1+s^2)^2*a*b) * Real.sin_sq_add_cos_sq t

theorem einsteinCylinder_metric (t a b : ℝ) (v w : Spatial) :
    B (sliceVelocity 0 t a v) (sliceVelocity 0 t b w) = -(a*b) + spatialDot v w := by
  rw [compactSlice_metric]; ring

def physicalSliceVelocity (R s t a : ℝ) (v : Spatial) : Ambient :=
  (R/(2*s)) • sliceVelocity s t a v

/-- Limiting pullback metric: the conformal representative on the time
unwrapping is −dt²+dΩ², not the round Euclidean S³ metric. -/
theorem physicalSlice_metric_limit (R t a b : ℝ) (hR : R ≠ 0) (v w : Spatial) :
    Filter.Tendsto (fun s : ℝ => (2*s/R)^2 *
      B (physicalSliceVelocity R s t a v) (physicalSliceVelocity R s t b w))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(a*b) + spatialDot v w)) := by
  have hc : Continuous (fun s : ℝ => -(1+s^2)^2*(a*b) + (1-s^2)^2*spatialDot v w) := by fun_prop
  have hlim := hc.continuousAt (x := 0)
  simp [ContinuousAt] at hlim
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsn : s ≠ 0 := ne_of_gt hs
  simp only [physicalSliceVelocity, B_smul, compactSlice_metric]
  field_simp

end AdS4CFT3.Geometry.GlobalTime
