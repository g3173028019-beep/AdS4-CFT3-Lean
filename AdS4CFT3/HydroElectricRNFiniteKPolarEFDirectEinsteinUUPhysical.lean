import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinUU
import AdS4CFT3.HydroElectricRNFiniteKPolarEFMetricSlope
/-!
# Both physical invariant equations imply the direct EF E_uu row

The full covariant radial-radial Einstein constraint satisfies
a short exact off-shell identity. The would-be third derivative
of the metric invariant cancels identically between the two
metric derivatives. The only residuals left are the two
coupled physical EF master-invariant equations.
-/
noncomputable section
set_option maxHeartbeats 1000000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

/-- The inverse-radius background satisfies x f′=3(f−1)+a x⁴. -/
def RNBlackeningIdentity (b:Background):Prop:=
  b.x*b.fp=3*(b.f-1)+b.a*b.x^4

theorem efEinsteinUU_offshell (b:Background) (k:ℂ) (j:EFInvariantJet)
    (φddd vdd:ℂ) (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (K:k^2= -b.K) (F:RNBlackeningIdentity b):
    efEinsteinUU b (efFrequency b k) k (efReadout b k j) (efReadoutD b k j φddd vdd)=
      -2*radialFactor b/(b.H*b.x)*efPResidual b k j+
        8/(b.H*b.K)*efVResidual b k j vdd:=by
  rcases b with ⟨a,q,w,x,f,H⟩
  rcases j with ⟨P,Pd,Pdd,V,Vd⟩
  unfold RNBlackeningIdentity at F
  dsimp [Background.fp,Background.K] at F K a0 q0 x0 H0
  have F0:f=1+(x^2*(a*q^2-H)-a*x^4)/3:=by
    linear_combination (norm:=ring) -F/3
  unfold efEinsteinUU efReadout efReadoutD
  dsimp only
  rw [K]
  dsimp [efVU,efUU,efVUD,efUUD,phiAux,phiAuxD,efVVPart,efVVPartD,
    vvPhiDCoef,vvPhiDCoefD,vvPhiCoef,vvPhiCoefD,vvVCoef,vvVCoefD,vvVDCoef,vvVDCoefD,
    efPResidual,efVResidual,radialFactor,factorD,Background.K,Background.fp,
    Background.fpp,Background.Hd,Background.Hdd,Background.α,Background.β,efFrequency]
  rw [F0]
  field_simp [a0,q0,x0,H0]
  ring

theorem efEinsteinUU_onshell (b:Background) (k:ℂ) (j:EFInvariantJet)
    (φddd vdd:ℂ) (dd:EFComponents)
    (a0:b.a≠0) (q0:b.q≠0) (x0:b.x≠0) (H0:b.H≠0)
    (K:k^2= -b.K) (F:RNBlackeningIdentity b)
    (P:efPResidual b k j=0) (V:efVResidual b k j vdd=0):
    efEinsteinResidual b (efFrequency b k) k (efReadout b k j)
      (efReadoutD b k j φddd vdd) dd 1 1=0:=by
  rw [efEinstein_uu_direct b _ _ _ _ _ a0 x0,
    efEinsteinUU_offshell b k j φddd vdd a0 q0 x0 H0 K F,P,V,mul_zero,mul_zero,add_zero]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
