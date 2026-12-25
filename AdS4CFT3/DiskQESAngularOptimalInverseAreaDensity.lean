import AdS4CFT3.DiskQESAngularStrictDualComparisonAreaBound

/-!
# The actual inverse of a positive-gap dual field has a well-defined nonnegative area density
Even when the inverse weighted gradient has not yet
been shown L², its true pointwise representatives
j_i/sqrt(gap) are AE measurable and its exact physical
square-root area density is a genuine nonnegative
measurable function. For an actual normalized area
current from a genuine weak gradient, this inverse
density agrees exactly AE with the original primal
area. This is the correct finite-area bridge for
weak dual optimization, not an assumed Sobolev inverse.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualDualInverseComponent (j : DiskEnergyHilbert) (i : Fin 2) (x : ℝ×ℝ):ℝ:=
  j i x/sqrt (actualWeakDualGap j x)

def actualDualInverseAreaDensity (j : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  exactAreaPrimalDensity x.1 (actualDualInverseComponent j 0 x) (actualDualInverseComponent j 1 x)

theorem actual_dual_inverse_component_measurable (j : DiskEnergyHilbert) (i : Fin 2):
    AEMeasurable (actualDualInverseComponent j i) diskMeasure :=
  (Lp.memLp (j i)).aestronglyMeasurable.aemeasurable.div
    (continuous_sqrt.measurable.comp_aemeasurable (actual_weak_dual_gap_measurable j))

theorem actual_dual_inverse_area_density_measurable (j : DiskEnergyHilbert):
    AEStronglyMeasurable (actualDualInverseAreaDensity j) diskMeasure := by
  have R:=actual_dual_inverse_component_measurable j 0
  have A:=actual_dual_inverse_component_measurable j 1
  have Z:AEMeasurable (fun x=>1+x.1^2*((actualDualInverseComponent j 0 x)^2+(actualDualInverseComponent j 1 x)^2)) diskMeasure:=
    aemeasurable_const.add ((measurable_fst.aemeasurable.pow_const (2:ℕ)).mul ((R.pow_const (2:ℕ)).add (A.pow_const (2:ℕ))))
  exact (((continuous_sqrt.measurable.comp_aemeasurable Z).sub aemeasurable_const).div
    (measurable_fst.aemeasurable.pow_const (2:ℕ))).aestronglyMeasurable

theorem actual_dual_inverse_area_density_nonneg (j : DiskEnergyHilbert):
    0≤ᵐ[diskMeasure] actualDualInverseAreaDensity j := by
  filter_upwards [ae_actual_depth] with x X
  unfold actualDualInverseAreaDensity exactAreaPrimalDensity
  have A:1≤sqrt (1+x.1^2*((actualDualInverseComponent j 0 x)^2+(actualDualInverseComponent j 1 x)^2)):=by
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  exact div_nonneg (sub_nonneg.mpr A) (sq_nonneg _)

theorem actual_dual_inverse_area_density_roundtrip (u : DiskEnergyHilbert):
    actualDualInverseAreaDensity (exactWeakAreaForceVector u)=ᵐ[diskMeasure] weakPhysicalAreaDensity u := by
  filter_upwards [actual_weak_area_force_inverse_component_ae u 0,actual_weak_area_force_inverse_component_ae u 1,
    exact_area_primal_agrees_weak_density u] with x X Y Z
  unfold actualDualInverseAreaDensity
  change exactAreaPrimalDensity x.1 ((exactWeakAreaForceVector u) 0 x/sqrt (actualWeakDualGap (exactWeakAreaForceVector u) x))
    ((exactWeakAreaForceVector u) 1 x/sqrt (actualWeakDualGap (exactWeakAreaForceVector u) x))=_
  rw [X,Y]
  exact Z

theorem actual_dual_inverse_area_from_positive_gap {j : DiskEnergyHilbert} {x : ℝ×ℝ}
    (G : 0<actualWeakDualGap j x):
    actualDualInverseAreaDensity j x=(1/sqrt (actualWeakDualGap j x)-1)/x.1^2 := by
  let z:=sqrt (actualWeakDualGap j x)
  have Z:0<z:=sqrt_pos.mpr G
  have E:z^2=1-x.1^2*((j 0 x)^2+(j 1 x)^2):=sq_sqrt G.le
  have R:1+x.1^2*((j 0 x/z)^2+(j 1 x/z)^2)=z⁻¹^2:=by
    field_simp [Z.ne']
    nlinarith only [E]
  unfold actualDualInverseAreaDensity actualDualInverseComponent exactAreaPrimalDensity
  change (sqrt (1+x.1^2*((j 0 x/z)^2+(j 1 x/z)^2))-1)/x.1^2=(1/z-1)/x.1^2
  rw [R,sqrt_sq (inv_nonneg.mpr Z.le),one_div]

#print axioms actual_dual_inverse_area_density_roundtrip
#print axioms actual_dual_inverse_area_from_positive_gap
end AdS4CFT3.DiskQES.Angular
