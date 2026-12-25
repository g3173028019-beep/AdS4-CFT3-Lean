import AdS4CFT3.ThermalHairHomogeneousLegacyUniformArealEquilibria

/-! # True blackening mixed jet at ordinary first variation regularity

The original areal blackening is F(s,r)=r²−1−2m(s,r)/r.
The parameter mass jet and its ordinary mixed first derivative
determine the true ordinary derivative of F_r. The quotient
rule is used only where actual radial differentiability of m
holds; a genuine compact radial profile family supplies this
on a neighborhood of the parameter at each exterior radius.
No joint parameter-spatial C² is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

def legacyWeakBlackVariation (m:QBFArealChart→ℝ) (t r:ℝ):ℝ:=
  -2*legacyUniformVariation m t r/r

theorem legacy_weak_blackening_radial_formula
    {m:QBFArealChart→ℝ} {s r:ℝ} (rn:r≠0)
    (D:DifferentiableAt ℝ (qBFFamilySlice m s) r):
    HasDerivAt (qBFMetricBlack m s)
      (2*r-2*deriv (qBFFamilySlice m s) r/r+2*m (s,r)/r^2) r:=by
  have H:=(((hasDerivAt_id' r).fun_pow 2).sub_const 1).fun_sub
    ((D.hasDerivAt.const_mul 2).fun_div (hasDerivAt_id' r) rn)
  apply H.congr_deriv
  simp only [qBFFamilySlice,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [rn] <;> ring

namespace LegacyUniformArealEquilibria
variable {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t V v1 v2 m χ φ p)
include A

theorem black_variation_radial {r:ℝ} (hr:R<r):
    HasDerivAt (legacyWeakBlackVariation m t)
      (-2*deriv (legacyUniformVariation m t) r/r+2*legacyUniformVariation m t r/r^2) r:=by
  have rn: r≠0:=(A.radius.trans hr).ne'
  have D:DifferentiableAt ℝ (legacyUniformVariation m t) r:=
    A.massJet.variationRadial r hr
  apply ((D.hasDerivAt.const_mul (-2)).fun_div (hasDerivAt_id' r) rn).congr_deriv
  field_simp [rn] <;> ring

theorem blackening_mixed_ordinary_jet {r:ℝ} (hr:R<r)
    (N:∀ᶠ s in 𝓝 t,DifferentiableAt ℝ (qBFFamilySlice m s) r):
    HasDerivAt (fun s=>deriv (qBFMetricBlack m s) r)
      (deriv (legacyWeakBlackVariation m t) r) t:=by
  have rn: r≠0:=(A.radius.trans hr).ne'
  have g:HasDerivAt (fun s=>deriv (qBFFamilySlice m s) r)
      (deriv (legacyUniformVariation m t) r) t:=A.massJet.mixed r hr
  have d:HasDerivAt (fun s=>m (s,r)) (legacyUniformVariation m t r) t:=A.massJet.parameter_jet hr
  have H:=(((g.const_mul 2).div_const r).const_sub (2*r)).fun_add
    ((d.const_mul 2).div_const (r^2))
  have E:(fun s=>deriv (qBFMetricBlack m s) r)=ᶠ[𝓝 t]
      (fun s=>2*r-2*deriv (qBFFamilySlice m s) r/r+2*m (s,r)/r^2):=by
    filter_upwards [N] with s S using (legacy_weak_blackening_radial_formula rn S).deriv
  rw [(A.black_variation_radial hr).deriv]
  exact (H.congr_of_eventuallyEq E).congr_deriv (by ring)

end LegacyUniformArealEquilibria

#print axioms LegacyUniformArealEquilibria.blackening_mixed_ordinary_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
