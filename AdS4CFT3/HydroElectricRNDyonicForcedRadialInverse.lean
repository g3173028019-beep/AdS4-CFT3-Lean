import AdS4CFT3.HydroElectricRNDyonicCompactMasterODE
/-!
# The reference Green operator is an actual differential inverse

Extract the inhomogeneous compact radial inverse for an arbitrary
continuous forcing profile. This is needed when both the potential and
the principal lapse change with the total RN charge; the already solved
two-variable family is not used as a Taylor surrogate.
-/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN
open AdS4CFT3.Planar SeedMoment
namespace Forced

def fluxIntegral (A:X) (u:ℝ):ℂ:= -(∫v in u..1,(1-(v:ℂ))*DC.lift (φ*A) v)
def slope (A:X) (u:ℝ):ℂ:=DC.lift (-actual.H A) u
def relative (P:X) (u:ℝ):ℂ:=1-∫v in u..1,DC.lift P v

theorem pointwise {u:ℝ} (hx:u∈Icc (0:ℝ) 1) (A:X):
    (wgt u:ℂ)*slope A u=fluxIntegral A u:=by
  let v:=Hrange u hx
  have F:=flux_substitution D φ A v
  change (1-(u:ℂ))^2*actual.H A v=(((g u*seed u)⁻¹:ℝ):ℂ)*_ at F
  have nz:((g u:ℂ)*(seed u:ℂ))≠0:=by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (SeedMoment.positive hx).1.ne')
      (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  push_cast at F
  have M:(1-(u:ℂ))^2*actual.H A v*((g u:ℂ)*(seed u:ℂ))=
      ∫y in u..1,(1-(y:ℂ))*DC.lift (φ*A) y:=by
    apply (eq_div_iff nz).mp;simpa only [v,Hrange,div_eq_inv_mul] using F
  unfold slope;rw [liftEq _ hx];unfold fluxIntegral wgt aweight
  push_cast;change _*(-actual.H A v)=_
  linear_combination (norm:=ring) -M

theorem fluxD {u:ℝ} (hx:u∈Icc (0:ℝ) 1) (A:X):
    HasDerivAt (fluxIntegral A) ((1-(u:ℂ))*(seed u:ℂ)*DC.lift A u) u:=by
  have c:Continuous (fun z:ℝ=>(1-(z:ℂ))*DC.lift (φ*A) z):=
    (continuous_const.sub Complex.continuous_ofReal).mul (DC.liftC _)
  have D:=intervalIntegral.integral_hasDerivAt_left (a:=u) (b:=(1:ℝ))
    (c.intervalIntegrable ..) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply D.neg.congr_deriv
  change -(-((1-(u:ℂ))*(DC.lift φ u*DC.lift A u)))=_
  rw [neg_neg,lift_φ hx];ring

theorem differential_inverse {u:ℝ} (hu:u∈Ioo (0:ℝ) 1) (A:X):
    ∃d:ℂ,HasDerivAt (slope A) d u ∧
      (SeedMoment.f u:ℂ)*d+((SeedMoment.fp u-χ+2*SeedMoment.f u*ratio u:ℝ):ℂ)*slope A u=
        DC.lift A u:=by
  have hc:u∈Icc (0:ℝ) 1:=⟨hu.1.le,hu.2.le⟩
  have positiveW (v:ℝ) (hv:v∈Ioo (0:ℝ) 1):wgt v≠0:=by
    apply mul_ne_zero _ (Real.exp_ne_zero _)
    exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hv.2.ne'))
      (SeedMoment.positive ⟨hv.1.le,hv.2.le⟩).1.ne'
  have eq:slope A=ᶠ[𝓝 u] fun v:ℝ=>fluxIntegral A v/(wgt v:ℂ):=by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (positiveW v hv))).mpr
    rw [mul_comm];exact pointwise ⟨hv.1.le,hv.2.le⟩ A
  have J:=((fluxD hc A).fun_div (wgtD hc).ofReal_comp (Complex.ofReal_ne_zero.mpr (positiveW u hu))).congr_of_eventuallyEq eq
  refine ⟨_,J,?_⟩
  have W:wgt u=(1-u)*seed u*SeedMoment.f u:=by unfold wgt aweight SeedMoment.f;ring
  rw [←pointwise hc A,W];unfold wgtP;push_cast
  have n1:(1:ℂ)-(u:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast hu.2.ne')
  have ns:(seed u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have nf:(SeedMoment.f u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (sub_ne_zero.mpr hu.2.ne') (SeedMoment.positive hc).1.ne')
  field_simp [n1,ns,nf] <;>ring

theorem primitiveD (P:X) (u:ℝ):HasDerivAt (relative P) (DC.lift P u) u:=by
  have c:=DC.liftC P
  have d:=intervalIntegral.integral_hasDerivAt_left (a:=u) (b:=(1:ℝ)) (c.intervalIntegrable ..)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply ((hasDerivAt_const u (1:ℂ)).fun_sub d).congr_deriv;ring
theorem primitive_value (P:X) (u:Dom):relative P u=1-primitive P u:=by
  rw [integral_substitution];rfl

end Forced
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN
