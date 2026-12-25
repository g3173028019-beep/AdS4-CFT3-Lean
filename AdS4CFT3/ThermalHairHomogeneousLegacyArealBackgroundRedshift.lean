import AdS4CFT3.ThermalHairHomogeneousLegacyArealBackgroundGradient

/-!
# True physical redshift derivative from the original hyperbolic family

The original static Einstein and KG equations yield
the speed and scalar-gradient jets. For Z=S'+γr p²S,
the derivative of the true Schur redshift reduces to
    Z'=2(D+S)/r²−2γ p² S.
The potential terms and scalar force terms cancel
against the actual Klein–Gordon row. This is the
precise redshift equation of the physical compact
constraint geometry, with no assumption of its
validity on the original real family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology

theorem legacy_areal_drive_radial_jet {γ r:ℝ} {V b p:ℝ→ℝ}
    (rn:r≠0) (V1:HasDerivAt V (b r*p r) r):
    HasDerivAt (legacyArealDrive γ V)
      (3+1/r^2-2*γ*V r-2*γ*r*b r*p r) r:=by
  have I:=hasDerivAt_id' r
  have inv:HasDerivAt (fun x:ℝ=>1/x) (-1/r^2) r:=by
    convert (hasDerivAt_const r (1:ℝ)).fun_div I rn using 1 <;> simp
  have E:=((I.const_mul 3).fun_sub inv).fun_sub ((I.fun_mul V1).const_mul (2*γ))
  convert E using 1
  · funext x
    unfold legacyArealDrive
    ring
  · ring

theorem legacy_real_redshift_from_geometric_jets {γ r:ℝ}
    {D F p V b:ℝ→ℝ} (rn:r≠0) (sn:legacyArealSpeed D F r≠0)
    (D1:HasDerivAt D (γ*r*(p r)^2*D r) r)
    (S1:HasDerivAt (legacyArealSpeed D F)
      (D r*legacyArealDrive γ V r-legacyArealSpeed D F r/r) r)
    (P1:HasDerivAt p
      (D r*b r/legacyArealSpeed D F r-2*p r/r-
        legacyArealRedshift γ D F p V r*p r/legacyArealSpeed D F r+γ*r*(p r)^3) r)
    (V1:HasDerivAt V (b r*p r) r):
    HasDerivAt (legacyArealRedshift γ D F p V) (2*(D r+legacyArealSpeed D F r)/r^2-
        2*γ*(p r)^2*legacyArealSpeed D F r) r:=by
  have I:=hasDerivAt_id' r
  have E:=
    ((D1.fun_mul (legacy_areal_drive_radial_jet (γ:=γ) (b:=b) (p:=p) rn V1)).fun_sub (S1.fun_div I rn)).fun_add
      ((((I.fun_mul (P1.fun_pow 2)).fun_mul S1).const_mul γ))
  convert E using 1
  · funext x
    unfold legacyArealRedshift
    ring
  · unfold legacyArealRedshift legacyArealDrive
    field_simp [rn,sn]
    ring

set_option maxHeartbeats 500000 in
theorem legacy_areal_redshift_radial_jet
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r)
    (sn:legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r≠0):
    HasDerivAt (legacyArealRedshift γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (deriv (qBFFamilySlice φ t)) (fun x=>V (φ (t,x))))
      (2*(qBFMetricLapse χ t r+legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r)/r^2-
        2*γ*(deriv (qBFFamilySlice φ t) r)^2*legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t) r) r:=
  legacy_real_redshift_from_geometric_jets (γ:=γ) (r:=r) (D:=qBFMetricLapse χ t)
    (F:=qBFMetricBlack m t) (p:=deriv (qBFFamilySlice φ t)) (V:=fun x=>V (φ (t,x)))
    (b:=fun x=>v1 (φ (t,x))) (A.radius.trans hr).ne' sn
    (A.background.lapse r hr) (legacy_areal_speed_radial_jet A hr)
    (legacy_areal_gradient_radial_jet A hr sn) (legacy_areal_potential_radial_jet A hr)

#print axioms legacy_real_redshift_from_geometric_jets
#print axioms legacy_areal_redshift_radial_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
