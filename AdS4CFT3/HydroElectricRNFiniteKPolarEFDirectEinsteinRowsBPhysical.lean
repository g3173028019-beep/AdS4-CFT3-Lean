import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinRowsB
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinUUPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricSecondLong
/-!
# Direct EF mixed-radial and spatial Einstein equations

The two actual coupled invariant wave equations generate every
spatial Einstein residual in the regular null gauge. Each
identity is off shell; no use is made of the already established
Schwarzschild equations or general gauge covariance.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

theorem efEinsteinZZ_offshell (b:Background) (k:ℂ) (j:EFInvariantJet)
    (φddd vdd:ℂ) (dd:EFComponents)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (K:k^2= -b.K) (F:RNBlackeningIdentity b):
    efEinsteinZZ b (efFrequency b k) k (efReadout b k j) (efReadoutD b k j φddd vdd) dd=
      radialFactor b*(b.H*b.x^2+2*b.f)/(2*b.H*b.x)*efPResidual b k j-
        2*(b.H*b.x^2+2*b.f)/(b.H*b.K)*efVResidual b k j vdd:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases j with ⟨P,Pd,Pdd,V,Vd⟩
  unfold RNBlackeningIdentity at F
  dsimp [Background.fp,Background.K] at F K a0 q0 x0 H0
  have F0:f=1+(x^2*(a*q^2-H)-a*x^4)/3:=by
    linear_combination (norm:=ring) -F/3
  unfold efEinsteinZZ efReadout efReadoutD
  dsimp only
  rw [K]
  dsimp [efVV,efVU,efUU,efVZ,efGaugeV,efGaugeU,efVVD,efVUD,efUUD,efVZD,
    efGaugeVD,efGaugeAux,efGaugeAuxD,phiAux,phiAuxD,efVVPart,efVVPartD,
    vvPhiDCoef,vvPhiDCoefD,vvPhiCoef,vvPhiCoefD,vvVCoef,vvVCoefD,vvVDCoef,vvVDCoefD,
    efPResidual,efVResidual,radialFactor,factorD,Background.K,Background.fp,
    Background.fpp,Background.Hd,Background.Hdd,Background.α,Background.β,efFrequency]
  rw [F0]
  field_simp [a0,q0,x0,H0]
  ring_nf
  try rw [K]
  ring

theorem efEinsteinYY_offshell (b:Background) (k:ℂ) (j:EFInvariantJet)
    (φddd vdd:ℂ) (dd:EFComponents)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (K:k^2= -b.K) (F:RNBlackeningIdentity b):
    efEinsteinYY b (efFrequency b k) k (efReadout b k j) (efReadoutD b k j φddd vdd) dd=
      ((radialFactor b-2)*b.x/2+b.f*radialFactor b/(b.H*b.x))*efPResidual b k j-
        2*(b.H*b.x^2+2*b.f)/(b.H*b.K)*efVResidual b k j vdd:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases j with ⟨P,Pd,Pdd,V,Vd⟩
  unfold RNBlackeningIdentity at F
  dsimp [Background.fp,Background.K] at F K a0 q0 x0 H0
  have F0:f=1+(x^2*(a*q^2-H)-a*x^4)/3:=by
    linear_combination (norm:=ring) -F/3
  unfold efEinsteinYY efReadout efReadoutD
  dsimp [efVV,efVU,efUU,efVZ,efGaugeV,efGaugeU,efVVD,efVUD,efUUD,efVZD,
    efGaugeVD,efGaugeAux,efGaugeAuxD,phiAux,phiAuxD,efVVPart,efVVPartD,
    vvPhiDCoef,vvPhiDCoefD,vvPhiCoef,vvPhiCoefD,vvVCoef,vvVCoefD,vvVDCoef,vvVDCoefD,
    efPResidual,efVResidual,radialFactor,factorD,Background.K,Background.fp,
    Background.fpp,Background.Hd,Background.Hdd,Background.α,Background.β,efFrequency]
  rw [F0]
  field_simp [a0,q0,x0,H0]
  ring_nf
  rw [K]
  ring

theorem efEinsteinUZ_offshell (b:Background) (k:ℂ) (j:EFInvariantJet)
    (φddd vdd:ℂ) (dd:EFComponents)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (K:k^2= -b.K) (F:RNBlackeningIdentity b):
    efEinsteinUZ b (efFrequency b k) k (efReadout b k j) (efReadoutD b k j φddd vdd)
      (efLongSecond b k j φddd vdd dd)=
      -k*radialFactor b/b.H*efPResidual b k j+
        4*k*b.x/(b.H*b.K)*efVResidual b k j vdd:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases j with ⟨P,Pd,Pdd,V,Vd⟩
  unfold RNBlackeningIdentity at F
  dsimp [Background.fp,Background.K] at F K a0 q0 x0 H0
  have F0:f=1+(x^2*(a*q^2-H)-a*x^4)/3:=by
    linear_combination (norm:=ring) -F/3
  unfold efEinsteinUZ efReadout efReadoutD efLongSecond
  dsimp [efVV,efVU,efUU,efVZ,efGaugeV,efGaugeU,efVVD,efVUD,efUUD,efVZD,
    efVZDD,efGaugeVD,efGaugeAux,efGaugeAuxD,phiAux,phiAuxD,phiAuxDD,efVVPart,efVVPartD,
    vvPhiDCoef,vvPhiDCoefD,vvPhiCoef,vvPhiCoefD,vvVCoef,vvVCoefD,vvVDCoef,vvVDCoefD,
    efPResidual,efVResidual,radialFactor,factorD,Background.K,Background.fp,
    Background.fpp,Background.Hd,Background.Hdd,Background.α,Background.β,efFrequency]
  rw [F0]
  field_simp [a0,q0,x0,H0]
  ring_nf
  rw [K]
  ring

/-- Four direct covariant constraints in the regular EF gauge. -/
theorem efEinstein_spatial_onshell (b:Background) (k:ℂ) (j:EFInvariantJet)
    (φddd vdd:ℂ) (dd:EFComponents)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (K:k^2= -b.K) (F:RNBlackeningIdentity b)
    (P:efPResidual b k j=0) (V:efVResidual b k j vdd=0):
    let r:=efEinsteinResidual b (efFrequency b k) k (efReadout b k j)
      (efReadoutD b k j φddd vdd) (efLongSecond b k j φddd vdd dd)
    r 1 1=0∧r 1 2=0∧r 2 2=0∧r 3 3=0:=by
  dsimp only
  refine ⟨efEinsteinUU_onshell b k j φddd vdd _ a0 q0 x0 H0 K F P V,?_,?_,?_⟩
  · rw [efEinstein_uz_direct b _ _ _ _ _ a0 x0,
      efEinsteinUZ_offshell b k j φddd vdd dd a0 q0 x0 H0 K F,P,V,mul_zero,mul_zero,add_zero]
  · rw [efEinstein_zz_direct b _ _ _ _ _ a0 x0,
      efEinsteinZZ_offshell b k j φddd vdd _ a0 q0 x0 H0 K F,P,V,mul_zero,mul_zero,sub_zero]
  · rw [efEinstein_yy_direct b _ _ _ _ _ a0 x0,
      efEinsteinYY_offshell b k j φddd vdd _ a0 q0 x0 H0 K F,P,V,mul_zero,mul_zero,sub_zero]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
