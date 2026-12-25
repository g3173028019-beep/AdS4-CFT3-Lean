import AdS4CFT3.DiskQESCovariantNormalHessian

/-! # Exact full normal Hessian at an arbitrary real line parameter

A local spatial stability theorem requires control of the
literal first derivative throughout a compact parameter
neighborhood, not solely the five-jet identity at zero.
Translation of the true normal curve supplies the same
physical Hessian formula at every strictly spacelike point,
and the actual first variation has that derivative there.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

theorem covariant_normal_line_second_at {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b k r s u v l : ℝ)
    (D : 0<determinant t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v)):
    HasDerivAt (deriv (fun z=>temporalFixedSpatialAreaDensity t (h+z*k) (p+z*r) (q+z*s) (a+z*u) (b+z*v)))
      (covariantNormalSecondVariationDensity t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v) k r s u v) l := by
  let f:=fun z=>temporalFixedSpatialAreaDensity t (h+z*k) (p+z*r) (q+z*s) (a+z*u) (b+z*v)
  have E:=actual_covariant_normal_line_area_second_variation T (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v) k r s u v D
  have F:(fun z=>temporalFixedSpatialAreaDensity t (h+l*k+z*k) (p+l*r+z*r) (q+l*s+z*s) (a+l*u+z*u) (b+l*v+z*v))=
      fun z=>f (l+z):=by
    funext z
    unfold f
    congr 1 <;> ring
  rw [F] at E
  have E1:deriv (fun z=>f (l+z))=(fun z=>deriv f (l+z)):=funext (deriv_comp_const_add f l)
  rw [E1] at E
  have A:HasDerivAt (fun z:ℝ=>z-l) 1 l:=by simpa using (hasDerivAt_id l).sub_const l
  have B:=E.comp_of_eq l A (by simp)
  try simp only [sub_self,mul_one] at B
  have C:(fun z=>deriv f (l+z)) ∘ (fun z:ℝ=>z-l)=deriv f:=by
    funext z
    change deriv f (l+(z-l))=deriv f z
    rw [show l+(z-l)=z by ring]
  rw [C] at B
  exact B

theorem covariant_normal_first_density_line_derivative {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b k r s u v l : ℝ)
    (D : 0<determinant t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v)):
    HasDerivAt (fun z=>covariantNormalFirstVariationDensity t (h+z*k) (p+z*r) (q+z*s) (a+z*u) (b+z*v) k r s u v)
      (covariantNormalSecondVariationDensity t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v) k r s u v) l := by
  have E:=covariant_normal_line_second_at T h p q a b k r s u v l D
  apply E.congr_of_eventuallyEq
  have C:Continuous (fun z=>determinant t (h+z*k) (p+z*r) (q+z*s) (a+z*u) (b+z*v)):=by
    unfold determinant redshift K minor
    fun_prop
  have W:∀ᶠz in 𝓝 l,0<determinant t (h+z*k) (p+z*r) (q+z*s) (a+z*u) (b+z*v):=
    C.continuousAt.eventually (lt_mem_nhds D)
  filter_upwards [W] with z Z
  exact (covariant_normal_area_line_variation_at T h p q a b k r s u v z Z).deriv.symm

#print axioms covariant_normal_first_density_line_derivative
end AdS4CFT3.DiskQES.Covariant
