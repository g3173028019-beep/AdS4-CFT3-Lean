import AdS4CFT3.ThermalHairPolarFrequencyNormalRows
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The regular ingoing primitive as a bounded operator, with the exact width

The two slow fields are reconstructed by integrating their regular
normals from the left endpoint. Bundling this map as continuous linear
is essential to operator-norm spectral analyticity. Both arbitrary
prescribed horizon constants survive unchanged.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex MeasureTheory
open scoped Topology Interval

variable {R b : ℝ}

def primitive0 (rb : R≤b) (u : SlabPath R b) : SlabPath R b :=
  ⟨fun x=>∫ t in R..(x:ℝ),extendPath rb u t,
    (intervalIntegral.continuous_primitive
      ((u.continuous.comp continuous_projIcc).intervalIntegrable) R).comp continuous_subtype_val⟩

theorem primitive0_add (rb : R≤b) (u v : SlabPath R b) :
    primitive0 rb (u+v)=primitive0 rb u+primitive0 rb v := by
  ext x
  change (∫ t in R..(x:ℝ),extendPath rb u t+extendPath rb v t)=_+_
  exact intervalIntegral.integral_add
    ((u.continuous.comp continuous_projIcc).intervalIntegrable _ _) ((v.continuous.comp continuous_projIcc).intervalIntegrable _ _)

theorem primitive0_scalar (rb : R≤b) (z : ℂ) (u : SlabPath R b) :
    primitive0 rb (z • u)=z • primitive0 rb u := by
  ext x
  change (∫t in R..(x:ℝ),z • extendPath rb u t)=z • (∫t in R..(x:ℝ),extendPath rb u t)
  exact intervalIntegral.integral_smul z _

theorem primitive0_estimate (rb : R≤b) (u : SlabPath R b) : ‖primitive0 rb u‖≤(b-R)*‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr rb) (norm_nonneg _))).mpr
  intro x
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖u‖)
    (fun t _=>u.norm_coe_le_norm (projIcc R b rb t))).trans
  rw [abs_of_nonneg (sub_nonneg.mpr x.property.1),mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right x.property.2 _) (norm_nonneg _)

def integralOp (rb : R≤b) : Op (SlabPath R b) :=
  (show SlabPath R b→ₗ[ℂ]SlabPath R b from
    { toFun:=primitive0 rb, map_add':=primitive0_add rb, map_smul':=primitive0_scalar rb }).mkContinuous (b-R) (primitive0_estimate rb)

theorem norm_integralOp (rb : R≤b) : ‖integralOp rb‖≤b-R :=
  (integralOp rb).opNorm_le_bound (sub_nonneg.mpr rb) (primitive0_estimate rb)

theorem primitive_initial (rb : R≤b) (C : ℂ) (u : SlabPath R b) :
    C+integralOp rb u ⟨R,⟨le_rfl,rb⟩⟩=C := by
  change C+(∫t in R..R,extendPath rb u t)=C;simp

theorem primitive_normal {r : ℝ} {rb : R≤b} (e : r∈Ioo R b) (C : ℂ) (u : SlabPath R b) :
    HasDerivAt (fun t=>C+extendPath rb (integralOp rb u) t) (extendPath rb u r) r := by
  have c:Continuous (extendPath rb u):=u.continuous.comp continuous_projIcc
  have eq:(fun t=>C+extendPath rb (integralOp rb u) t)=ᶠ[𝓝 r] fun t=>C+∫x in R..t,extendPath rb u x:=by
    filter_upwards [Ioo_mem_nhds e.1 e.2] with t et
    simp [extendPath,integralOp,primitive0,projIcc_of_mem _ (Ioo_subset_Icc_self et)]
  exact ((intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add C).congr_of_eventuallyEq eq

#print axioms norm_integralOp
#print axioms primitive_normal
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
