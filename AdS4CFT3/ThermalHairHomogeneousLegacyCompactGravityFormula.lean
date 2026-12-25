import AdS4CFT3.ThermalHairHomogeneousLegacyCompactOnShellAreal
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakBlackeningMixedJet

/-! # Literal compact gravity formula of the original areal Einstein–scalar branch

For m(s,u) with u=(R(s)/r)² and the true ordinary compact
derivative m_u, the original F=r²−1−2m/r gives
  F_r=2R/√u + (2u/R²) (m+2u m_u).
Multiplying by the actual lapse D yields the physical
near-horizon gravity. The expression has finite coefficients
on any compact near-horizon band separated from u=0. This
formula will construct the compact Hawking profile from
the original mass, compact mass normal and lapse profiles,
instead of assuming an independent gravity profile.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem legacy_compact_blackening_radial_formula
    {R r:ℝ} (Rp:0<R) (hr:R<r)
    {M:ℝ→ℝ} {dm:ℝ}
    (D:HasDerivAt M dm (physicalArealCompactCoordinate R r)):
    HasDerivAt (fun x=>x^2-1-2*M (physicalArealCompactCoordinate R x)/x)
      (2*R/Real.sqrt (physicalArealCompactCoordinate R r)+
        (2*physicalArealCompactCoordinate R r/R^2)*
        (M (physicalArealCompactCoordinate R r)+2*physicalArealCompactCoordinate R r*dm)) r:=by
  have rr:=Rp.trans hr
  let u:=physicalArealCompactCoordinate R r
  have U:HasDerivAt (physicalArealCompactCoordinate R) (legacyCompactArealRadial R r) r:=
    legacyCompactArealRadial_jet rr.ne'
  have M0:=D.comp r U
  have X:=(((hasDerivAt_id' r).fun_pow 2).sub_const 1).fun_sub
    ((M0.const_mul 2).fun_div (hasDerivAt_id' r) rr.ne')
  apply X.congr_deriv
  have ru:=legacyCompactInverseAreal_pullback Rp rr
  unfold legacyCompactInverseAreal at ru
  change _=2*R/Real.sqrt u+(2*u/R^2)*(M u+2*u*dm)
  rw [show 2*R/Real.sqrt u=2*r by rw [mul_div_assoc,ru]]
  unfold legacyCompactArealRadial
  simp only [Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  change _=2*r+(2*(R/r)^2/R^2)*(M ((R/r)^2)+2*(R/r)^2*dm)
  unfold physicalArealCompactCoordinate
  field_simp [rr.ne',Rp.ne'] <;> ring

theorem legacy_compact_areal_gravity_formula
    {s:ℝ} {R:ℝ→ℝ} {m χ:ℝ→ℝ→ℝ} {dm r:ℝ}
    (Rp:0<R s) (hr:R s<r)
    (D:HasDerivAt (m s) dm (physicalArealCompactCoordinate (R s) r)):
    qBFMetricLapse (legacyCompactChart R χ) s r*
      deriv (qBFMetricBlack (legacyCompactChart R m) s) r=
      Real.exp (-(χ s (physicalArealCompactCoordinate (R s) r)))*
      (2*R s/Real.sqrt (physicalArealCompactCoordinate (R s) r)+
        (2*physicalArealCompactCoordinate (R s) r/(R s)^2)*
        (m s (physicalArealCompactCoordinate (R s) r)+2*physicalArealCompactCoordinate (R s) r*dm)):=by
  have E:=legacy_compact_blackening_radial_formula Rp hr D
  change Real.exp (-(χ s (physicalArealCompactCoordinate (R s) r)))*_ =_
  rw [show deriv (qBFMetricBlack (legacyCompactChart R m) s) r=
    2*R s/Real.sqrt (physicalArealCompactCoordinate (R s) r)+
      (2*physicalArealCompactCoordinate (R s) r/(R s)^2)*
      (m s (physicalArealCompactCoordinate (R s) r)+2*physicalArealCompactCoordinate (R s) r*dm) from E.deriv]

#print axioms legacy_compact_areal_gravity_formula
end AdS4CFT3.Scalar.Thermal.Homogeneous
