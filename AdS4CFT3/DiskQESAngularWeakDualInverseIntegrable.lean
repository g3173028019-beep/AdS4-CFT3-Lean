import AdS4CFT3.DiskQESAngularWeakDualInverseGradient

/-!
# Exact inverse current at positive AE gap with genuine inverse integrability
Uniform strict saturation is sufficient but not needed
for exact primal reconstruction: when the dual gap is
positive almost everywhere and the true inverse
weighted components are L², the inverse vector is
well-defined in the actual energy Hilbert space.
For every actual weak gradient, its exact normalized
area current satisfies these two conditions and the
actual inverse class recovers the original gradient.
This captures the full weak domain without artificially
assuming a uniform pointwise scaled-slope bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def PhysicalDualInverseIntegrable (j : DiskEnergyHilbert):Prop:=
  ∀i:Fin 2,MemLp (fun x=>j i x/sqrt (actualWeakDualGap j x)) 2 diskMeasure

def actualWeakDualIntegrableInverse (j : DiskEnergyHilbert) (J : PhysicalDualInverseIntegrable j):DiskEnergyHilbert:=
  WithLp.toLp 2 ![(J 0).toLp _,(J 1).toLp _]

theorem actual_weak_dual_integrable_inverse_reps (j : DiskEnergyHilbert) (J : PhysicalDualInverseIntegrable j):
    ((actualWeakDualIntegrableInverse j J) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>j 0 x/sqrt (actualWeakDualGap j x)) ∧
    ((actualWeakDualIntegrableInverse j J) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>j 1 x/sqrt (actualWeakDualGap j x)):=
  ⟨(J 0).coeFn_toLp,(J 1).coeFn_toLp⟩

theorem actual_weak_dual_integrable_inverse_normalizes (j : DiskEnergyHilbert) (J : PhysicalDualInverseIntegrable j)
    (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x):
    exactWeakAreaForceVector (actualWeakDualIntegrableInverse j J)=j := by
  let u:=actualWeakDualIntegrableInverse j J
  obtain ⟨R,T⟩:=actual_weak_dual_integrable_inverse_reps j J
  obtain ⟨A,B⟩:=actual_weak_area_force_vector_representatives u
  apply PiLp.ext
  intro i
  fin_cases i
  · apply Lp.ext
    filter_upwards [R,T,A,G] with x X Y U V
    change ((exactWeakAreaForceVector u) 0) x=j 0 x
    rw [U]
    change u 0 x/sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))=j 0 x
    rw [X,Y]
    exact (actual_weak_dual_inverse_normalization V).1
  · apply Lp.ext
    filter_upwards [R,T,B,G] with x X Y U V
    change ((exactWeakAreaForceVector u) 1) x=j 1 x
    rw [U]
    change u 1 x/sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))=j 1 x
    rw [X,Y]
    exact (actual_weak_dual_inverse_normalization V).2

theorem actual_weak_area_force_gap_identity (u : DiskEnergyHilbert):
    ∀ᵐx ∂diskMeasure,actualWeakDualGap (exactWeakAreaForceVector u) x=
      (sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2)))⁻¹^2 := by
  obtain ⟨R,T⟩:=actual_weak_area_force_vector_representatives u
  filter_upwards [R,T] with x X Y
  unfold actualWeakDualGap
  rw [X,Y]
  exact (actual_area_current_dual_gap x.1 (u 0 x) (u 1 x)).1

theorem actual_weak_area_force_gap_positive_ae (u : DiskEnergyHilbert):
    ∀ᵐx ∂diskMeasure,0<actualWeakDualGap (exactWeakAreaForceVector u) x := by
  filter_upwards [actual_weak_area_force_gap_identity u] with x X
  rw [X]
  positivity

theorem actual_weak_area_force_inverse_component_ae (u : DiskEnergyHilbert) (i : Fin 2):
    (fun x=>(exactWeakAreaForceVector u) i x/sqrt (actualWeakDualGap (exactWeakAreaForceVector u) x))
      =ᵐ[diskMeasure] (u i:ℝ×ℝ→ℝ) := by
  obtain ⟨R,T⟩:=actual_weak_area_force_vector_representatives u
  have G:=actual_weak_area_force_gap_identity u
  fin_cases i
  · filter_upwards [R,G] with x X Y
    change (exactWeakAreaForceVector u) 0 x/sqrt (actualWeakDualGap (exactWeakAreaForceVector u) x)=u 0 x
    rw [X,Y]
    let A:=sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))
    have Z:0<A:=sqrt_pos.mpr (by positivity)
    change (u 0 x/A)/sqrt (A⁻¹^2)=u 0 x
    rw [sqrt_sq (inv_nonneg.mpr Z.le)]
    field_simp [Z.ne']
  · filter_upwards [T,G] with x X Y
    change (exactWeakAreaForceVector u) 1 x/sqrt (actualWeakDualGap (exactWeakAreaForceVector u) x)=u 1 x
    rw [X,Y]
    let A:=sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))
    have Z:0<A:=sqrt_pos.mpr (by positivity)
    change (u 1 x/A)/sqrt (A⁻¹^2)=u 1 x
    rw [sqrt_sq (inv_nonneg.mpr Z.le)]
    field_simp [Z.ne']

theorem actual_weak_area_force_inverse_integrable (u : DiskEnergyHilbert):
    PhysicalDualInverseIntegrable (exactWeakAreaForceVector u):=
  fun i=>(Lp.memLp (u i)).ae_eq (actual_weak_area_force_inverse_component_ae u i).symm

theorem actual_weak_area_force_integrable_inverse_roundtrip (u : DiskEnergyHilbert):
    actualWeakDualIntegrableInverse (exactWeakAreaForceVector u) (actual_weak_area_force_inverse_integrable u)=u := by
  obtain ⟨R,T⟩:=actual_weak_dual_integrable_inverse_reps (exactWeakAreaForceVector u) (actual_weak_area_force_inverse_integrable u)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact Lp.ext (R.trans (actual_weak_area_force_inverse_component_ae u 0))
  · exact Lp.ext (T.trans (actual_weak_area_force_inverse_component_ae u 1))

#print axioms actual_weak_dual_integrable_inverse_normalizes
#print axioms actual_weak_area_force_integrable_inverse_roundtrip
end AdS4CFT3.DiskQES.Angular
