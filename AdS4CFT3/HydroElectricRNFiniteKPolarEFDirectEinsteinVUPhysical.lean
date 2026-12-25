import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinRowsA
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinUUPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricSecondTime
/-!
# Direct EF temporal Einstein closure

The mixed time/space row cancels identically and E_vv=f E_vu
for the regular invariant readout. The remaining time/radial
row is a regular linear combination of both coupled invariant
wave residuals and their first derivatives, with no inverse f.
-/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def vuPCoef (b:Background) (k:ℂ):ℂ:=
  -b.x*(radialFactor b+1/2)+b.K*radialFactor b*b.x/b.H-
  2*b.f*(radialFactor b+1)/(b.H*b.x)-efFrequency b k*radialFactor b/b.H+
  b.f*b.K*(radialFactor b)^2/(b.H^2*b.x)
def vuVCoef (b:Background) (k:ℂ):ℂ:=
  4*(3-b.a*b.x^4+efFrequency b k*b.x)/(b.H*b.K)-4*b.f*radialFactor b/b.H^2

theorem efEinsteinVU_offshell (b:Background) (k:ℂ) (j:EFInvariantJet)
    (φddd vdd vddd:ℂ) (dd:EFComponents)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (K:k^2= -b.K) (F:RNBlackeningIdentity b):
    efEinsteinVU b (efFrequency b k) k (efReadout b k j) (efReadoutD b k j φddd vdd)
      (efTimeLongSecond b k j φddd vdd vddd dd)=
      b.f*radialFactor b/b.H*efPResidualD b k j φddd-
      4*b.f*b.x/(b.H*b.K)*efVResidualD b k j vdd vddd+
      vuPCoef b k*efPResidual b k j+vuVCoef b k*efVResidual b k j vdd:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases j with ⟨P,Pd,Pdd,V,Vd⟩
  unfold RNBlackeningIdentity at F
  dsimp [Background.fp,Background.K] at F K a0 q0 x0 H0
  have F0:f=1+(x^2*(a*q^2-H)-a*x^4)/3:=by
    linear_combination (norm:=ring) -F/3
  unfold efEinsteinVU efReadout efReadoutD efTimeLongSecond
  dsimp [efVV,efVU,efUU,efVZ,efGaugeV,efGaugeU,efVVD,efVUD,efUUD,efVZD,
    efVVDD,efVVPartDD,vvPhiDCoefDD,vvPhiCoefDD,vvVCoefDD,vvVDCoefDD,
    quotientHDD,quotientH2DD,fR,fRD,fRDD,factorDD,backgroundFppD,
    efPResidual,efVResidual,efPResidualD,efVResidualD,invariantAlphaD,invariantBetaD,
    vuPCoef,vuVCoef,Background.α,Background.β,
    efGaugeVD,efGaugeAux,efGaugeAuxD,phiAux,phiAuxD,efVVPart,efVVPartD,
    vvPhiDCoef,vvPhiDCoefD,vvPhiCoef,vvPhiCoefD,vvVCoef,vvVCoefD,vvVDCoef,vvVDCoefD,
    radialFactor,factorD,Background.K,Background.fp,Background.fpp,Background.Hd,
    Background.Hdd,efFrequency]
  field_simp [a0,q0,x0,H0]
  ring_nf
  have K3:k^3= -(a*q^2)*k:=by linear_combination (norm:=ring) k*K
  have K4:k^4=(a*q^2)^2:=by linear_combination (norm:=ring) (k^2-a*q^2)*K
  try rw [K4]
  try rw [K3]
  try rw [K]
  ring_nf
  rw [F0]
  ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
