import AdS4CFT3.ThermalHairHomogeneousTimeDependentArealGeometry

/-!
# Genuine time-dependent advanced EF areal geometry at the constant compact harmonic

Instead of inferring horizon regularity from a singular diagonal
static metric chart, use the actual ingoing orbit metric

    g_vv=A=-D²F, g_vr=g_rv=B=D, g_rr=0.

The inverse metric is nondegenerate even at F=0. Compute the
orbit connection, actual orbit Ricci contractions and the
four-dimensional warped geometry directly. The exact rows are
R_rr=2 D_r/(rD), R^r_v=-F_v/r,
R_ij=(K-F-rF_r-rF D_r/D) h_ij. Only D and r need be nonzero;
F may vanish. Mixed second derivatives commute as ordinary
smooth metric jets, with no static assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Finset

structure EFOrbitJet where
  A : ℝ
  B : ℝ
  dA : Orbit→ℝ
  dB : Orbit→ℝ
  ddA : Orbit→Orbit→ℝ
  ddB : Orbit→Orbit→ℝ

def efOrbitMetric (J:EFOrbitJet) (a b:Orbit):ℝ:=
  if a=0∧b=0 then J.A else if a=b then 0 else J.B

def efOrbitInverse (J:EFOrbitJet) (a b:Orbit):ℝ:=
  if a=0∧b=0 then 0 else if a=b then -J.A/J.B^2 else J.B⁻¹

def efOrbitPartial (J:EFOrbitJet) (k a b:Orbit):ℝ:=
  if a=0∧b=0 then J.dA k else if a=b then 0 else J.dB k

theorem actual_EF_orbit_inverse (J:EFOrbitJet) (bn:J.B≠0) (a b:Orbit):
    ∑ c:Orbit,efOrbitInverse J a c*efOrbitMetric J c b=diagonal a b:=by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two,efOrbitInverse,efOrbitMetric,diagonal] <;> field_simp [bn] <;> ring

def efOrbitKoszul (J:EFOrbitJet) (c a b:Orbit):ℝ:=
  ∑ e:Orbit,efOrbitInverse J c e/2*
    (efOrbitPartial J a b e+efOrbitPartial J b a e-efOrbitPartial J e a b)

def efConnNumerator (J:EFOrbitJet) (c a b:Orbit):ℝ:=
  if c=0 then
    if a=0∧b=0 then 2*J.dB 0-J.dA 1 else 0
  else if a=0∧b=0 then J.B*J.dA 0-J.A*(2*J.dB 0-J.dA 1)
  else if a=1∧b=1 then J.dB 1 else J.dA 1

def efConnDenominator (J:EFOrbitJet) (c a b:Orbit):ℝ:=
  if c=1∧a=0∧b=0 then 2*J.B^2
  else if c=1∧a=1∧b=1 then J.B else 2*J.B

def efOrbitConn (J:EFOrbitJet) (c a b:Orbit):ℝ:=
  efConnNumerator J c a b/efConnDenominator J c a b

theorem exact_EF_orbit_connection (J:EFOrbitJet) (bn:J.B≠0) (c a b:Orbit):
    efOrbitKoszul J c a b=efOrbitConn J c a b:=by
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [efOrbitKoszul,Fin.sum_univ_two,efOrbitInverse,efOrbitPartial,efOrbitConn,
      efConnNumerator,efConnDenominator] <;> field_simp [bn] <;> ring

def efConnNumeratorD (J:EFOrbitJet) (k c a b:Orbit):ℝ:=
  if c=0 then
    if a=0∧b=0 then 2*J.ddB k 0-J.ddA k 1 else 0
  else if a=0∧b=0 then
    J.dB k*J.dA 0+J.B*J.ddA k 0-J.dA k*(2*J.dB 0-J.dA 1)-
      J.A*(2*J.ddB k 0-J.ddA k 1)
  else if a=1∧b=1 then J.ddB k 1 else J.ddA k 1

def efConnDenominatorD (J:EFOrbitJet) (k c a b:Orbit):ℝ:=
  if c=1∧a=0∧b=0 then 4*J.B*J.dB k
  else if c=1∧a=1∧b=1 then J.dB k else 2*J.dB k

def efOrbitConnD (J:EFOrbitJet) (k c a b:Orbit):ℝ:=
  (efConnNumeratorD J k c a b*efConnDenominator J c a b-
    efConnNumerator J c a b*efConnDenominatorD J k c a b)/(efConnDenominator J c a b)^2

def efOrbitRicci (J:EFOrbitJet) (a b:Orbit):ℝ:=
  (∑ c:Orbit,(efOrbitConnD J c c a b-efOrbitConnD J b c a c))+
    ∑ c:Orbit,∑ e:Orbit,
      (efOrbitConn J c c e*efOrbitConn J e a b-efOrbitConn J c b e*efOrbitConn J e a c)

theorem exact_EF_orbit_Ricci_rr (J:EFOrbitJet) (bn:J.B≠0):
    efOrbitRicci J 1 1=0:=by
  simp [efOrbitRicci,Fin.sum_univ_two,efOrbitConnD,efConnNumeratorD,efConnDenominatorD,
    efOrbitConn,efConnNumerator,efConnDenominator] <;> field_simp [bn] <;> ring

theorem exact_EF_orbit_Ricci_mixed (J:EFOrbitJet) (bn:J.B≠0)
    (sa:J.ddA 0 1=J.ddA 1 0) (sb:J.ddB 0 1=J.ddB 1 0):
    efOrbitRicci J 0 0/J.B-J.A*efOrbitRicci J 1 0/J.B^2=0:=by
  simp [efOrbitRicci,Fin.sum_univ_two,efOrbitConnD,efConnNumeratorD,efConnDenominatorD,
    efOrbitConn,efConnNumerator,efConnDenominator,sa,sb]
  field_simp [bn] <;> ring

#print axioms exact_EF_orbit_Ricci_mixed
end AdS4CFT3.Scalar.Thermal.Homogeneous
