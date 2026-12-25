import AdS4CFT3.DiskQESLocalScalarWeakPrimitive

/-!
# Actual FTC for a weak derivative equal a.e. to a continuous function
The absolute-continuous primitive is upgraded to genuine pointwise
differentiability on the open interior interval.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
/-- An actual primitive of an integrable function that is a.e. equal to
a continuous local representative differentiates to that representative. -/
theorem scalar_actual_primitive_derivative_ae_continuous {r s c : ℝ} {f g : ℝ→ℝ}
    (RS : r<s) (GC : ContinuousOn g (Icc r s)) (E : f=ᵐ[volume.restrict (Ioo r s)] g)
    {t : ℝ} (T : t∈Ioo r s):
    HasDerivAt (fun u=>c+∫x in r..u,f x) (g t) t := by
  have E0:∀ᵐx ∂volume,x∈Ioo r s→f x=g x:=(ae_restrict_iff' measurableSet_Ioo).mp E
  have EQ:∀u∈Ioo r s,(∫x in r..u,f x)=∫x in r..u,g x:=by
    intro u U
    apply intervalIntegral.integral_congr_ae
    filter_upwards [E0] with x Y X
    rw [uIoc_of_le U.1.le] at X
    exact Y ⟨X.1,X.2.trans_lt U.2⟩
  have I:IntervalIntegrable g volume r t:=
    (GC.mono (Icc_subset_Icc_right T.2.le)).intervalIntegrable_of_Icc T.1.le
  have N:Icc r s∈𝓝 t:=Icc_mem_nhds T.1 T.2
  have C:ContinuousAt g t:=GC.continuousAt N
  have M:=GC.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) measurableSet_Icc t
  rw [nhdsWithin_eq_nhds.mpr N] at M
  have D:HasDerivAt (fun u=>c+∫x in r..u,g x) (g t) t:=
    (intervalIntegral.integral_hasDerivAt_right I M C).const_add c
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with u U
  rw [EQ u U]

#print axioms scalar_actual_primitive_derivative_ae_continuous
end AdS4CFT3.DiskQES.Angular
