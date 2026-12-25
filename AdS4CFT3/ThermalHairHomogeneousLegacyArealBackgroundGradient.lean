import AdS4CFT3.ThermalHairHomogeneousLegacyArealBackgroundSpeed

/-!
# Original true KG equation yields the compactified scalar-gradient jet

Use the original physical real momentum equation
(D r² F φ′)'=D r²V′(φ) and true speed S=DF from
the original Einstein mass/lapse constraints.
Then p'=D b/S−Z p/S−2p/r+γr p³, where
Z=S'+γr p² S is the actual Schur redshift.
This is the exact physical input of the current
constraint geometry, derived from the original
nonlinear family rather than supplied independently.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology

theorem legacy_real_KG_gradient_from_speed
    {R γ:ℝ} {D F φ b V:ℝ→ℝ} (G:QBFJacobiBackground R γ D F φ b)
    {r:ℝ} (hr:R<r) (rp:0<r) (sn:legacyArealSpeed D F r≠0)
    (S:HasDerivAt (legacyArealSpeed D F)
      (D r*legacyArealDrive γ V r-legacyArealSpeed D F r/r) r):
    HasDerivAt (deriv φ)
      (D r*b r/legacyArealSpeed D F r-2*deriv φ r/r-
        legacyArealRedshift γ D F (deriv φ) V r*deriv φ r/legacyArealSpeed D F r+
        γ*r*(deriv φ r)^3) r:=by
  let p:=deriv φ
  let s:=legacyArealSpeed D F
  have pd:DifferentiableAt ℝ p r:=G.scalar₂ r hr
  have I:=hasDerivAt_id' r
  have E:=((I.fun_pow 2).fun_mul S).fun_mul pd.hasDerivAt
  have Q:HasDerivAt (qBFRadialMomentum D F φ)
      (((2*r)*s r+r^2*(D r*legacyArealDrive γ V r-s r/r))*p r+
        r^2*s r*deriv p r) r:=by
    convert E using 1
    · funext x
      unfold qBFRadialMomentum p legacyArealSpeed
      ring
    · ring
  have eq:=Q.unique (G.kg r hr)
  apply pd.hasDerivAt.congr_deriv
  unfold legacyArealRedshift
  change deriv p r=D r*b r/s r-2*p r/r-
    (D r*legacyArealDrive γ V r-s r/r+γ*r*(p r)^2*s r)*p r/s r+γ*r*(p r)^3
  have sn':s r≠0:=sn
  field_simp [rp.ne',sn'] at eq ⊢
  linear_combination eq

theorem legacy_areal_gradient_radial_jet
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r)
    (sn:legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r≠0):
    HasDerivAt (deriv (qBFFamilySlice φ t))
      (qBFMetricLapse χ t r*v1 (φ (t,r))/legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r-
        2*deriv (qBFFamilySlice φ t) r/r-
        legacyArealRedshift γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
          (deriv (qBFFamilySlice φ t)) (fun x=>V (φ (t,x))) r*
          deriv (qBFFamilySlice φ t) r/legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r+
        γ*r*(deriv (qBFFamilySlice φ t) r)^3) r:=
  legacy_real_KG_gradient_from_speed A.background hr (A.radius.trans hr) sn (legacy_areal_speed_radial_jet A hr)

#print axioms legacy_real_KG_gradient_from_speed
#print axioms legacy_areal_gradient_radial_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
