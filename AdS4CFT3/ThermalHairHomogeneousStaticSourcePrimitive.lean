import AdS4CFT3.ThermalHairJostExhaustion

/-!
# Genuine inhomogeneous radial source primitive on the open exterior

A regular source Q, multiplied by 1 in the fixed Jost kernel,
produces the affine drive ∫dr/p ∫Q. The linear horizon zero
of the principal coefficient controls the inner primitive,
so the source drive is continuous including the horizon.
Locally agreeing cutoffs produce one actual full-radius
continuous drive, with zero value at the physical tip.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Jost
open scoped Topology Interval

def staticSourcePrimitive (R:ℝ) (w Q:ℝ→ℂ) (p:ℝ→ℝ) (r:ℝ):ℂ:=
  Jost.integral R (max R r+1) w Q p (fun _=>1) (max R r)

theorem staticSourcePrimitive_agrees
    {R b:ℝ} {w Q:ℝ→ℂ} {p:ℝ→ℝ} (rb:R<b) {r:ℝ} (hr:r≤b):
    staticSourcePrimitive R w Q p r=
      Jost.integral R b w Q p (fun _=>1) (max R r):=by
  let x:=max R r
  have xr:R≤x:=le_max_left _ _
  have xb:x≤b:=max_le rb.le hr
  unfold staticSourcePrimitive
  rcases le_total (x+1) b with h|h
  · exact Jost.integral_agrees h ⟨xr,(lt_add_one x).le⟩
  · exact (Jost.integral_agrees h ⟨xr,xb⟩).symm

theorem staticSourcePrimitive_horizon (R:ℝ) (w Q:ℝ→ℂ) (p:ℝ→ℝ):
    staticSourcePrimitive R w Q p R=0:=by
  simp [staticSourcePrimitive,Jost.integral]

theorem staticSourcePrimitive_continuous
    {R:ℝ} {w Q:ℝ→ℂ} {p:ℝ→ℝ} (A:Jost.Admissible R w Q p):
    Continuous (staticSourcePrimitive R w Q p):=by
  apply continuous_iff_continuousAt.mpr
  intro r
  let b:=max R r+1
  have rb:R<b:=(le_max_left _ _).trans_lt (lt_add_one _)
  have r0:r<b:=(le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨c,M,B⟩:=A b rb
  have C:Continuous (fun x:ℝ=>Jost.integral R b w Q p (fun _=>1) (max R x)):=
    (B.primitive_continuous continuous_const).comp (continuous_const.max continuous_id)
  apply C.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds r0] with x hx
  exact staticSourcePrimitive_agrees rb hx.le

theorem staticSourcePrimitive_exterior_slab
    {R b:ℝ} {w Q:ℝ→ℂ} {p:ℝ→ℝ} (rb:R<b) {r:ℝ} (hr:r∈Icc R b):
    staticSourcePrimitive R w Q p r=Jost.integral R b w Q p (fun _=>1) r:=by
  rw [staticSourcePrimitive_agrees rb hr.2,max_eq_right hr.1]

#print axioms staticSourcePrimitive_continuous
end AdS4CFT3.Scalar.Thermal.Homogeneous
