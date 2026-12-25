import AdS4CFT3.ThermalHairJacobiOnShell

/-!
# True real compactifying speed from the original static Einstein mass equation

For an actual original on-shell family, its fixed
parameter slice has D=e^(−χ), hyperbolic blackening
F=r²−1−2m/r, S=DF and scalar gradient p=φ′.
Differentiating the original mass constraint gives
F'=3r−1/r−F/r−γrFp²−2γrV, and the genuine lapse
equation then cancels the kinetic term in S':
    S'=D(3r−1/r−2γrV)−S/r.
This is the first actual geometry input needed to
construct the finite-hair physical compact
background from the original family, rather than
postulating its Schur-redshift data independently.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology

def legacyArealDrive (γ:ℝ) (V:ℝ→ℝ) (r:ℝ):ℝ:=
  3*r-1/r-2*γ*r*V r

def legacyArealSpeed (D F:ℝ→ℝ) (r:ℝ):ℝ:=D r*F r

def legacyArealRedshift (γ:ℝ) (D F p V:ℝ→ℝ) (r:ℝ):ℝ:=
  D r*legacyArealDrive γ V r-legacyArealSpeed D F r/r+
    γ*r*(p r)^2*legacyArealSpeed D F r

theorem legacy_areal_blackening_radial_jet
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r):
    HasDerivAt (qBFMetricBlack m t)
      (3*r-1/r-qBFMetricBlack m t r/r-
        γ*r*qBFMetricBlack m t r*(deriv (qBFFamilySlice φ t) r)^2-2*γ*r*V (φ (t,r))) r:=by
  have rp:=A.radius.trans hr
  have M:=qBFrad_slice_jet ((A.massSmooth r hr).differentiableAt (by norm_num))
  have p:deriv (qBFFamilySlice φ t) r=qBFRadPartial φ t r:=
    (qBFrad_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).deriv
  have B:HasDerivAt (qBFFamilySlice m t)
      (γ*r^2*(qBFMetricBlack m t r*(deriv (qBFFamilySlice φ t) r)^2/2+V (φ (t,r)))) r:=by
    apply M.congr_deriv
    rw [p]
    exact (A.mass r hr).self_of_nhds
  have I:=hasDerivAt_id' r
  have Q:=((I.fun_pow 2).sub_const 1).fun_sub ((B.const_mul 2).fun_div I rp.ne')
  apply Q.congr_deriv
  unfold qBFMetricBlack qBFFamilySlice
  field_simp [rp.ne']
  ring

theorem legacy_areal_speed_radial_jet
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r):
    HasDerivAt (legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t))
      (qBFMetricLapse χ t r*legacyArealDrive γ (fun x=>V (φ (t,x))) r-
        legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r/r) r:=by
  apply ((A.background.lapse r hr).fun_mul (legacy_areal_blackening_radial_jet A hr)).congr_deriv
  unfold legacyArealSpeed legacyArealDrive
  ring

theorem legacy_areal_potential_radial_jet
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>V (φ (t,x))) (v1 (φ (t,r))*deriv (qBFFamilySlice φ t) r) r:=by
  exact (A.potential r hr).comp r
    (qBFrad_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).differentiableAt.hasDerivAt

theorem legacy_areal_force_radial_jet
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>v1 (φ (t,x))) (v2 (φ (t,r))*deriv (qBFFamilySlice φ t) r) r:=by
  exact (A.curvature r hr).comp r
    (qBFrad_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).differentiableAt.hasDerivAt

#print axioms legacy_areal_blackening_radial_jet
#print axioms legacy_areal_speed_radial_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
