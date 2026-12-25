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

/-- The difference E_vv−f E_vu needs only the longitudinal
first slope and metric values: all temporal second derivatives,
Maxwell perturbations and other metric slopes cancel. -/
lemma efEinsteinVV_diff (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (x0:b.x≠0) (F:RNBlackeningIdentity b):
    efEinsteinVV b s k e d dd-b.f*efEinsteinVU b s k e d dd=
      e.vv*(-k^2/2+s/b.x)+e.vu*(b.f*k^2/2-2*b.f*s/b.x)+
      e.uu*b.f^2*s/b.x+e.vz*(b.fp*k/2+k*s)-d.vz*b.f*k/2:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  dsimp [RNBlackeningIdentity,Background.fp,Background.K] at F x0
  have F0:f=1+(x^2*(a*q^2-H)-a*x^4)/3:=by
    linear_combination (norm:=ring) -F/3
  unfold efEinsteinVV efEinsteinVU
  dsimp [Background.fp,Background.fpp,Background.K]
  rw [F0]
  field_simp [x0]
  ring

theorem efEinsteinVV_VU_identity (b:Background) (k:ℂ) (j:EFInvariantJet)
    (φddd vdd:ℂ) (dd:EFComponents)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (K:k^2= -b.K) (F:RNBlackeningIdentity b):
    efEinsteinVV b (efFrequency b k) k (efReadout b k j) (efReadoutD b k j φddd vdd) dd=
      b.f*efEinsteinVU b (efFrequency b k) k (efReadout b k j) (efReadoutD b k j φddd vdd) dd:=by
  apply sub_eq_zero.mp
  rw [efEinsteinVV_diff b _ _ _ _ _ x0 F]
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases j with ⟨P,Pd,Pdd,V,Vd⟩
  unfold RNBlackeningIdentity at F
  dsimp [Background.fp,Background.K] at F K a0 q0 x0 H0
  have F0:f=1+(x^2*(a*q^2-H)-a*x^4)/3:=by
    linear_combination (norm:=ring) -F/3
  unfold efReadout efReadoutD 
  dsimp [efVV,efVU,efUU,efVZ,efGaugeV,efGaugeU,efVVD,efVUD,efUUD,efVZD,
    
    efGaugeVD,efGaugeAux,efGaugeAuxD,phiAux,phiAuxD,efVVPart,efVVPartD,
    vvPhiDCoef,vvPhiDCoefD,vvPhiCoef,vvPhiCoefD,vvVCoef,vvVCoefD,vvVDCoef,vvVDCoefD,
    radialFactor,factorD,Background.K,Background.fp,Background.fpp,Background.Hd,
    Background.Hdd,efFrequency]
  rw [F0]
  field_simp [a0,q0,x0,H0]
  ring_nf
  have K3:k^3= -(a*q^2)*k:=by linear_combination (norm:=ring) k*K
  have K4:k^4=(a*q^2)^2:=by linear_combination (norm:=ring) (k^2-a*q^2)*K
  try rw [K4]
  try rw [K3]
  try rw [K]
  ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
