import AdS4CFT3.ThermalHairPolarIngoingInverse

/-!
# Bounded operators on the closed horizon slab

The advanced inverses act on continuous data all the way to the singular
endpoint, with a width-independent Lipschitz bound. In contrast, integrating
a prescribed ordinary slope from fixed horizon data gains one full power of
the slab width. These two different bounds make the coupled fixed point
possible without imposing a Taylor expansion or extra data at the tip.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Jost Set Filter MeasureTheory
open scoped Topology Interval

variable {R b l k : ℝ} {w m : ℝ→ℂ} {p : ℝ→ℝ} {mH : ℂ}

def InverseData.applyPath (A : InverseData R b l k w p m mH) (f : Jost.Path R b) : Jost.Path R b :=
  ⟨fun x=>filled R b w p mH (lift A.slab.width.le f) x,
    continuousOn_iff_continuous_restrict.mp (A.filled_cont (lift_cont _ _))⟩

def inverseCap (l : ℝ) (mH : ℂ) := max (1/l) (1/‖mH‖)

lemma InverseData.cap_nonneg (A : InverseData R b l k w p m mH) : 0≤ inverseCap l mH :=
  (one_div_nonneg.mpr A.slab.lower.le).trans (le_max_left ..)

lemma InverseData.apply_at (A : InverseData R b l k w p m mH) (f : Jost.Path R b) (x : Icc R b)
    (e : R<(x:ℝ)) : A.applyPath f x = raw R b w p (lift A.slab.width.le f) x := by
  simp [InverseData.applyPath,filled,e.ne']

lemma InverseData.apply_tip (A : InverseData R b l k w p m mH) (f : Jost.Path R b) :
    A.applyPath f ⟨R,⟨le_rfl,A.slab.width.le⟩⟩=f ⟨R,⟨le_rfl,A.slab.width.le⟩⟩/mH := by
  simp [InverseData.applyPath,filled,lift]

theorem InverseData.difference_at (A : InverseData R b l k w p m mH) (f g : Jost.Path R b) (x : Icc R b) :
    ‖A.applyPath f x-A.applyPath g x‖≤ inverseCap l mH*‖f-g‖ := by
  rcases x.property.1.eq_or_lt with eq|ex
  · have h:x=⟨R,⟨le_rfl,A.slab.width.le⟩⟩:=Subtype.ext eq.symm
    rw [h,A.apply_tip,A.apply_tip,←sub_div,norm_div,div_eq_inv_mul]
    have v:= (f-g).norm_coe_le_norm (⟨R,⟨le_rfl,A.slab.width.le⟩⟩:Icc R b)
    simpa [inverseCap,one_div] using mul_le_mul (le_max_right (l⁻¹) ‖mH‖⁻¹) v (norm_nonneg _) (by simpa [inverseCap,one_div] using A.cap_nonneg)
  · rw [A.apply_at f x ex,A.apply_at g x ex]
    let F:=lift A.slab.width.le f;let G:=lift A.slab.width.le g
    have fx:x.val∈Ioc R b:=⟨ex,x.property.2⟩
    have sub:raw R b w p F x-raw R b w p G x=raw R b w p (fun t=>F t-G t) x:=by
      simp only [raw,flux,trim,if_pos fx]
      rw [A.slab.inner_sub (lift_cont _ _) (lift_cont _ _)];ring
    rw [sub]
    have B:=(A.slab.flux_le_at (h:=fun t=>F t-G t) fx (B:=‖f-g‖)
      (fun t _=>(f-g).norm_coe_le_norm (projIcc R b A.slab.width.le t)))
    rw [one_mul] at B
    exact B.trans (by rw [div_eq_inv_mul];apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                      exact (by simpa [inverseCap,one_div] using (le_max_left l⁻¹ ‖mH‖⁻¹)))

theorem InverseData.lipschitz_bound (A : InverseData R b l k w p m mH) (f g : Jost.Path R b) :
    ‖A.applyPath f-A.applyPath g‖≤ inverseCap l mH*‖f-g‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg A.cap_nonneg (norm_nonneg _))).mpr (A.difference_at f g)

theorem InverseData.weighted_jet (A : InverseData R b l k w p m mH) (f : Jost.Path R b)
    {t : ℝ} (e : t∈Ioo R b) :
    HasDerivAt (fun s=>w s*(p s:ℂ)*lift A.slab.width.le (A.applyPath f) s) (w t*lift A.slab.width.le f t) t := by
  have eq:(fun s=>w s*(p s:ℂ)*lift A.slab.width.le (A.applyPath f) s)=ᶠ[𝓝 t]
      Jost.inner R b w (fun _=>1) (lift A.slab.width.le f):=by
    filter_upwards [Ioo_mem_nhds e.1 e.2] with s h
    have v:s∈Icc R b:=⟨h.1.le,h.2.le⟩;have j:s∈Ioc R b:=⟨h.1,h.2.le⟩
    dsimp [lift];rw [projIcc_of_mem _ v,A.apply_at _ _ h.1]
    simp only [raw,flux,trim,if_pos j]
    field_simp [A.slab.nonzero s j,Complex.ofReal_ne_zero.mpr (A.slab.positive j).ne']
  have J:=(A.slab.inner_jet (lift_cont _ f) e).congr_of_eventuallyEq eq
  simpa only [one_mul] using J

def primitivePath (rb : R≤b) (c : ℂ) (f : Jost.Path R b) : Jost.Path R b :=
  ⟨fun x=>c+∫ t in R..(x:ℝ),lift rb f t,
    continuous_const.add ((intervalIntegral.continuous_primitive ((lift_cont rb f).intervalIntegrable) R).comp continuous_subtype_val)⟩

theorem primitive_difference (rb : R≤b) (c : ℂ) (f g : Jost.Path R b) :
    ‖primitivePath rb c f-primitivePath rb c g‖≤(b-R)*‖f-g‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr rb) (norm_nonneg _))).mpr
  intro x;change ‖(c+_)-(c+_)‖≤_
  rw [add_sub_add_left_eq_sub,←intervalIntegral.integral_sub ((lift_cont rb f).intervalIntegrable ..)
    ((lift_cont rb g).intervalIntegrable ..)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=‖f-g‖) (fun t _=>(f-g).norm_coe_le_norm (projIcc R b rb t))).trans
  rw [abs_of_nonneg (sub_nonneg.mpr x.2.1),mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right x.2.2 _) (norm_nonneg _)

theorem primitive_jet (rb : R<b) (c : ℂ) (f : Jost.Path R b) {t : ℝ} (e : t∈Ioo R b) :
    HasDerivAt (lift rb.le (primitivePath rb.le c f)) (lift rb.le f t) t := by
  have eq:lift rb.le (primitivePath rb.le c f)=ᶠ[𝓝 t] (fun x=>c+∫ y in R..x,lift rb.le f y):=by
    filter_upwards [Ioo_mem_nhds e.1 e.2] with x hx
    simp [lift,primitivePath,projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
  exact ((intervalIntegral.integral_hasDerivAt_right ((lift_cont rb.le f).intervalIntegrable ..)
    ((lift_cont rb.le f).stronglyMeasurable.stronglyMeasurableAtFilter) (lift_cont rb.le f).continuousAt).const_add c).congr_of_eventuallyEq eq

#print axioms InverseData.weighted_jet
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
