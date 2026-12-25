import AdS4CFT3.DiskQESLocalScalarPrimitiveFTC

/-!
# Actual continuous weak-primitive representative with derivative recovery
A genuine absolutely continuous primitive is represented by a named
function so that both actual distributional current and height can be
lifted to their continuous scalar representatives without unfolding
their integrals at every subsequent weak pairing.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

structure ScalarWeakACRepresentative (r s : ℝ) (f g u : ℝ→ℝ) : Prop where
  continuous : ContinuousOn u (Icc r s)
  measured : u=ᵐ[volume.restrict (Ioo r s)] f
  derivative : ∀v:ℝ→ℝ,ContinuousOn v (Icc r s)→g=ᵐ[volume.restrict (Ioo r s)] v→
    ∀t∈Ioo r s,HasDerivAt u (v t) t

theorem actual_scalar_weak_AC_representative {r s : ℝ} (RS : r<s) {f g : ℝ→ℝ}
    (W : ScalarWeakDerivativeOn r s f g):
    ∃u:ℝ→ℝ,ScalarWeakACRepresentative r s f g u := by
  obtain ⟨c,E⟩:=scalar_weak_primitive_absolutelyContinuousOn RS W
  let u:=fun t=>c+∫x in r..t,g x
  have I:IntervalIntegrable g volume r s:=W.2.1
  have C:ContinuousOn u (Icc r s):=by
    have X:=intervalIntegral.continuousOn_primitive_interval' I (a:=r) left_mem_uIcc
    rw [uIcc_of_le RS.le] at X
    exact continuousOn_const.add X
  have E0:f=ᵐ[volume.restrict (Ioo r s)] u:=E
  refine ⟨u,⟨C,E0.symm,?_⟩⟩
  intro v V F t T
  exact scalar_actual_primitive_derivative_ae_continuous (c:=c) RS V F T

#print axioms actual_scalar_weak_AC_representative
end AdS4CFT3.DiskQES.Angular
