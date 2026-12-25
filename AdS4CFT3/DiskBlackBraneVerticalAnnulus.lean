import AdS4CFT3.DiskBlackBraneVerticalContinuity

/-!
# Genuine least-area comparison for compact planar-graph variations

Polar star-shapedness is not a hypothesis. Any C¹ height profile v(ρ,φ)
over a compact interior annulus in the boundary plane can be compared ray
by ray. Angular slope is arbitrary and not assumed small. If boundary
heights match, the area excess controls an explicit nonnegative integral,
which is strictly positive for any nonidentical radial height profile.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

structure PlanarRay (M a b : ℝ) (v p q : ℝ→ℝ) : Prop where
  exterior : ∀x∈Icc a b,v x∈exteriorHeight M
  tangent : ∀x∈Icc a b,HasDerivAt v (p x) x
  slope : ContinuousOn p (Icc a b)
  angular : ContinuousOn q (Icc a b)

def verticalRayArea (M a b : ℝ) (v p q : ℝ→ℝ) := ∫x in a..b,verticalAreaDensity M x (v x) (p x) (q x)
def leafAnnulusRayArea (M R a b : ℝ) := ∫x in a..b,leafVerticalArea M R x
def opticalMismatchCost (M R l a b : ℝ) (v : ℝ→ℝ) := ∫x in a..b,weightedHeightGap M R l v x

theorem planar_ray_boundary_work {M R l a b : ℝ} {v p q : ℝ→ℝ} (hM : 0≤M) (hr : 0<R) (L : l∈exteriorHeight M)
    (ap : 0<a) (ab : a≤b) (bR : b<R) (V : PlanarRay M a b v p q) :
    opticalMismatchCost M R l a b v≤verticalRayArea M a b v p q-leafAnnulusRayArea M R a b+
      heightWork M R l v b-heightWork M R l v a := by
  let I := Icc a b
  let A (x : ℝ) := verticalAreaDensity M x (v x) (p x) (q x)
  let B := leafVerticalArea M R
  let K (x : ℝ) := heightWorkRate M R l x (v x) (p x)
  let G := weightedHeightGap M R l v
  have sub : I⊆Ioo (0:ℝ) R := fun x hx=>⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩
  have U : ContinuousOn A I := fun x hx=>verticalArea_contWithin (sub hx).1 (V.exterior x hx)
    ((V.tangent x hx).continuousAt.continuousWithinAt) (V.slope x hx) (V.angular x hx)
  have U' : ContinuousOn B I := fun x hx=>(leafVerticalArea_contAt hM hr (sub hx)).continuousWithinAt
  have W : ContinuousOn K I := fun x hx=>heightWorkRate_contWithin hM hr (sub hx) L (V.exterior x hx)
    (V.tangent x hx).continuousAt.continuousWithinAt (V.slope x hx)
  have C : ContinuousOn G I := fun x hx=>weightedHeightGap_contWithin hM hr (sub hx) L (V.exterior x hx)
    (V.tangent x hx).continuousAt.continuousWithinAt
  have integ {f : ℝ→ℝ} (c : ContinuousOn f I) : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le ab]
  have D : ∫x in a..b,K x=heightWork M R l v b-heightWork M R l v a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>by
      rw [uIcc_of_le ab] at hx
      exact heightWork_d hM hr (sub hx) L (V.exterior x hx) (V.tangent x hx)) (integ W)
  have T := intervalIntegral.integral_mono_on ab (integ C) (integ ((U.sub U').add W))
    (fun x hx=>vertical_optical_support (l:=l) hM hr (sub hx) (V.exterior x hx) (p x) (q x))
  change (∫x in a..b,G x)≤∫x in a..b,A x-B x+K x at T
  rw [intervalIntegral.integral_add ((integ U).sub (integ U')) (integ W),
    intervalIntegral.integral_sub (integ U) (integ U'),D] at T
  change (∫x in a..b,G x)≤(∫x in a..b,A x)-(∫x in a..b,B x)+_-_
  linarith only [T]

theorem mismatch_cost_nonneg {M R l a b : ℝ} {v p q : ℝ→ℝ} (hM : 0≤M) (hr : 0<R) (L : l∈exteriorHeight M)
    (ap : 0<a) (ab : a≤b) (bR : b<R) (V : PlanarRay M a b v p q) : 0≤opticalMismatchCost M R l a b v := by
  apply intervalIntegral.integral_nonneg ab
  intro x hx; have I : x∈Ioo (0:ℝ) R := ⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩
  exact mul_nonneg (mul_nonneg I.1.le (leafNormalZ_pos hM hr I).le)
    (heightRemainder_nonneg hM L (altitude_exterior hM hr I) (V.exterior x hx))

theorem mismatch_cost_pos {M R l a b : ℝ} {v p q : ℝ→ℝ} (hM : 0≤M) (hr : 0<R) (L : l∈exteriorHeight M)
    (ap : 0<a) (ab : a<b) (bR : b<R) (V : PlanarRay M a b v p q)
    (diff : ∃x∈Icc a b,v x≠properAltitude M R x) : 0<opticalMismatchCost M R l a b v := by
  let G := weightedHeightGap M R l v
  have I {x} (hx : x∈Icc a b) : x∈Ioo (0:ℝ) R := ⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩
  have C : ContinuousOn G (Icc a b) := fun x hx=>weightedHeightGap_contWithin hM hr (I hx) L (V.exterior x hx)
    (V.tangent x hx).continuousAt.continuousWithinAt
  have A := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f:=fun _=>0) ab continuousOn_const C
    (fun x hx=>mul_nonneg (mul_nonneg (I (Ioc_subset_Icc_self hx)).1.le (leafNormalZ_pos hM hr (I (Ioc_subset_Icc_self hx))).le)
      (heightRemainder_nonneg hM L (altitude_exterior hM hr (I (Ioc_subset_Icc_self hx))) (V.exterior x (Ioc_subset_Icc_self hx)))) (by
        obtain ⟨x,hx,N⟩ := diff
        exact ⟨x,hx,mul_pos (mul_pos (I hx).1 (leafNormalZ_pos hM hr (I hx)))
          (heightRemainder_strict hM L (altitude_exterior hM hr (I hx)) (V.exterior x hx) N)⟩)
  simpa only [intervalIntegral.integral_zero,opticalMismatchCost,G] using A

theorem compact_planar_ray_minimum {M R a b : ℝ} {v p q : ℝ→ℝ} (hM : 0≤M) (hr : 0<R)
    (ap : 0<a) (ab : a≤b) (bR : b<R) (V : PlanarRay M a b v p q)
    (left : v a=properAltitude M R a) (right : v b=properAltitude M R b) :
    leafAnnulusRayArea M R a b≤verticalRayArea M a b v p q := by
  let l := properAltitude M R a
  have L : l∈exteriorHeight M := altitude_exterior hM hr ⟨ap,ab.trans_lt bR⟩
  have A := planar_ray_boundary_work hM hr L ap ab bR V
  have B := mismatch_cost_nonneg hM hr L ap ab bR V
  simp only [heightWork,left,right,sub_self,mul_zero,add_zero,sub_zero] at A
  linarith only [A,B]

theorem compact_planar_ray_strict {M R a b : ℝ} {v p q : ℝ→ℝ} (hM : 0≤M) (hr : 0<R)
    (ap : 0<a) (ab : a<b) (bR : b<R) (V : PlanarRay M a b v p q)
    (left : v a=properAltitude M R a) (right : v b=properAltitude M R b)
    (diff : ∃x∈Icc a b,v x≠properAltitude M R x) :
    leafAnnulusRayArea M R a b<verticalRayArea M a b v p q := by
  let l := properAltitude M R a
  have L : l∈exteriorHeight M := altitude_exterior hM hr ⟨ap,ab.le.trans_lt bR⟩
  have A := planar_ray_boundary_work hM hr L ap ab.le bR V
  have B := mismatch_cost_pos hM hr L ap ab bR V diff
  simp only [heightWork,left,right,sub_self,mul_zero,add_zero,sub_zero] at A
  linarith only [A,B]

#print axioms planar_ray_boundary_work
#print axioms compact_planar_ray_strict
end AdS4CFT3.DiskThermal.BlackBrane
