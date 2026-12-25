import AdS4CFT3.AnnularRTHyperbolicInversion

/-!
# The whole spatial map is invertible and preserves two-surface area

The inversion is a genuine bijection of upper half-space, not merely a
pointwise equality of two metric matrices. An explicit inverse maps the
coaxially transformed annular surface back into the two-disk geometry.
The area equality holds for arbitrary pairs of surface tangent vectors,
including nondiagonal parameterizations. Transported cutoff surfaces
are covered; equality for inequivalent UV regulators is not assumed.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def inverseMap (u v : ℝ) (p : UpperCoord) : UpperCoord :=
  let h:=centered3 1 p; let k:=v-u; let D:=norm3 h
  ⟨v+k*h.x/D,k*h.y/D,k*h.z/D⟩

def centerInvert (c h k : ℝ) (p : UpperCoord) : UpperCoord :=
  let D:=norm3 (centered3 c p)
  ⟨h+k*(p.x-c)/D,k*p.y/D,k*p.z/D⟩

theorem image_center_norm (c h k : ℝ) (p : UpperCoord) (nz : norm3 (centered3 c p)≠0) :
    norm3 (centered3 h (centerInvert c h k p))=k^2/norm3 (centered3 c p) := by
  simp only [centerInvert,centered3,norm3,dot3] at nz ⊢
  simp only [add_sub_cancel_left]
  field_simp [nz]

theorem round_trip (c h k : ℝ) (p : UpperCoord) (nz : norm3 (centered3 c p)≠0) (kp : k≠0) :
    centerInvert h c k (centerInvert c h k p)=p := by
  cases p with
  | mk x y z =>
    change UpperCoord.mk (c+k*((centerInvert c h k ⟨x,y,z⟩).x-h)/norm3 (centered3 h (centerInvert c h k ⟨x,y,z⟩)))
      (k*(centerInvert c h k ⟨x,y,z⟩).y/norm3 (centered3 h (centerInvert c h k ⟨x,y,z⟩)))
      (k*(centerInvert c h k ⟨x,y,z⟩).z/norm3 (centered3 h (centerInvert c h k ⟨x,y,z⟩)))=_
    rw [image_center_norm _ _ _ _ nz]
    simp only [centerInvert]; congr 1 <;> field_simp [nz,kp] <;> ring

theorem two_sided_upper_inverse {u v : ℝ} (ord : u<v) (p : UpperCoord) (hp : 0<p.z) :
    inverseMap u v (bulkMap u v p)=p ∧ bulkMap u v (inverseMap u v p)=p ∧ 0<(inverseMap u v p).z := by
  exact ⟨round_trip v 1 (v-u) p (denom_pos hp v).ne' (sub_pos.mpr ord).ne',
    round_trip 1 v (v-u) p (denom_pos hp 1).ne' (sub_pos.mpr ord).ne',
    div_pos (mul_pos (sub_pos.mpr ord) hp) (denom_pos hp 1)⟩

def areaGram (p a b : UpperCoord) := sqrt (hyperMetric p a a*hyperMetric p b b-(hyperMetric p a b)^2)
theorem surface_area_isometry {u v : ℝ} (ord : u<v) (p a b : UpperCoord) (hp : 0<p.z) :
    areaGram (bulkMap u v p) (mappedTangent (v-u) (centered3 v p) a) (mappedTangent (v-u) (centered3 v p) b)=areaGram p a b := by
  unfold areaGram; simp only [hyperbolic_isometry hp ord]

theorem boundary_level_realized {a b d u v x y : ℝ} (ha : 0<a) (hb : 0<b) (C : Coaxial a b d u v) (away : 0<circleNumerator v x y) :
    (norm3 (bulkMap u v ⟨x,y,0⟩)≤(u/a)^2 ↔ circleNumerator 0 x y≤a^2) ∧
    (((d-u)/b)^2≤norm3 (bulkMap u v ⟨x,y,0⟩) ↔ circleNumerator d x y≤b^2) := by
  have norm (c : ℝ) : norm3 (centered3 c ⟨x,y,0⟩)=circleNumerator c x y := by unfold norm3 dot3 centered3 circleNumerator; ring
  have E := map_radial_ratio (⟨x,y,0⟩:UpperCoord) u v ((norm v).trans_gt away).ne'
  rw [norm u,norm v] at E
  have ra : (u/a)^2=u/v := by rw [div_pow]; field_simp [ha.ne',(C.lo.trans C.ordered).ne']; linear_combination (norm:=ring_nf) u*C.product
  have rb : ((d-u)/b)^2=(d-u)/(d-v) := by rw [div_pow]; field_simp [hb.ne',(sub_pos.mpr C.hi).ne']; linear_combination (norm:=ring_nf) (d-u)*C.shiftedProduct
  rw [E,ra,rb]
  exact ⟨mapped_inner_disk C away,mapped_outer_disk C away⟩

#print axioms surface_area_isometry
#print axioms two_sided_upper_inverse
end AdS4CFT3.AnnularRT
