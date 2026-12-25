import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantPhysicalJet
/-!
# Direct covariant EF Einstein components

These rows are computed from the genuine inverse-radius
null-chart metric and Maxwell field, using the full connection
variation and no division by the blackening factor. They are
not transformed Schwarzschild rows.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFCovariant

def efEinsteinVV (b:Background) (s k:ℂ) (e d dd:EFComponents):ℂ:=
  e.vv*((3*(1/(b.x^2))) + ((-1/2)*b.fpp) + ((-1/2)*(k^2)) + (b.a*(b.x^2)) + (s*(1/(b.x^1))) + (-6*b.f*(1/(b.x^2))) + (2*b.fp*(1/(b.x^1))))+
  e.vu*((b.f*b.fpp) + (6*(b.f^2)*(1/(b.x^2))) + (-4*b.f*b.fp*(1/(b.x^1))) + (-2*b.a*b.f*(b.x^2)) + (-2*b.f*s*(1/(b.x^1))))+
  e.uu*((-3*(b.f^3)*(1/(b.x^2))) + ((-1/2)*b.f*(s^2)) + ((-1/2)*b.fpp*(b.f^2)) + ((-1/4)*b.f*(b.fp^2)) + (b.a*(b.f^2)*(b.x^2)) + ((-1/2)*s*(b.f^2)*(1/(b.x^1))) + ((1/4)*b.f*b.fp*s) + ((5/2)*b.fp*(b.f^2)*(1/(b.x^1))))+
  e.vz*((k*s) + ((1/2)*b.fp*k) + (-1*b.f*k*(1/(b.x^1))))+
  e.gaugeU*(-2*b.f*s*(b.x^2))+
  d.vv*(2*b.f*(1/(b.x^1)))+
  d.vu*((b.f*s) + ((1/2)*b.f*b.fp) + (-1*(b.f^2)*(1/(b.x^1))))+
  d.uu*(((1/2)*(b.f^3)*(1/(b.x^1))) + ((-1/4)*b.fp*(b.f^2)))+
  d.gaugeV*(2*b.f*(b.x^2))+
  dd.vv*((-1/2)*b.f)

lemma efEinstein_vv_direct (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    efEinsteinResidual b s k e d dd 0 0=efEinsteinVV b s k e d dd:=by
  simp [efEinsteinResidual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,efPhysicalVariationJet,efUnscaledH,efUnscaledHD,
    efUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,efMetricPert,
    invariantMetricMatrix,efFieldBackground,efFieldPert,efGaugePartialJet,
    invariantMaxwellVector,efWave,mm,EFCovariant.trans,trace,Fin.sum_univ_four,efEinsteinVV]
  field_simp [a0,x0]
  ring

def efEinsteinVU (b:Background) (s k:ℂ) (e d dd:EFComponents):ℂ:=
  e.vv*(-3*(1/(b.x^2)))+
  e.vu*(((1/2)*b.fpp) + (3*(1/(b.x^2))) + ((-1/2)*(k^2)) + (-1*b.a*(b.x^2)) + (-2*b.fp*(1/(b.x^1))) + (3*b.f*(1/(b.x^2))))+
  e.uu*(((-1/2)*(s^2)) + ((-1/4)*(b.fp^2)) + (-3*(b.f^2)*(1/(b.x^2))) + ((-1/2)*b.f*b.fpp) + ((1/4)*b.fp*s) + (b.a*b.f*(b.x^2)) + ((-3/2)*b.f*s*(1/(b.x^1))) + ((5/2)*b.f*b.fp*(1/(b.x^1))))+
  e.vz*(-1*k*(1/(b.x^1)))+
  e.gaugeU*(-2*s*(b.x^2))+
  d.vv*(2*(1/(b.x^1)))+
  d.vu*(s + ((1/2)*b.fp) + (-1*b.f*(1/(b.x^1))))+
  d.uu*(((1/2)*(b.f^2)*(1/(b.x^1))) + ((-1/4)*b.f*b.fp))+
  d.vz*((1/2)*k)+
  d.gaugeV*(2*(b.x^2))+
  dd.vv*(-1/2)

lemma efEinstein_vu_direct (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    efEinsteinResidual b s k e d dd 0 1=efEinsteinVU b s k e d dd:=by
  simp [efEinsteinResidual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,efPhysicalVariationJet,efUnscaledH,efUnscaledHD,
    efUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,efMetricPert,
    invariantMetricMatrix,efFieldBackground,efFieldPert,efGaugePartialJet,
    invariantMaxwellVector,efWave,mm,EFCovariant.trans,trace,Fin.sum_univ_four,efEinsteinVU]
  field_simp [a0,x0]
  ring

def efEinsteinVZ (b:Background) (s k:ℂ) (e d dd:EFComponents):ℂ:=
  e.vv*(k*(1/(b.x^1)))+
  e.vu*(((1/2)*b.fp*k) + ((1/2)*k*s) + (-1*b.f*k*(1/(b.x^1))))+
  e.uu*((-1/2)*b.f*k*s)+
  e.vz*((3*(1/(b.x^2))) + (b.fp*(1/(b.x^1))) + (-1*b.a*(b.x^2)) + (-3*b.f*(1/(b.x^2))))+
  e.gaugeV*(2*k*(b.x^2))+
  e.gaugeU*(-2*b.f*k*(b.x^2))+
  d.vv*((-1/2)*k)+
  d.vu*((1/2)*b.f*k)+
  d.vz*(((1/2)*s) + (b.f*(1/(b.x^1))))+
  dd.vz*((-1/2)*b.f)

lemma efEinstein_vz_direct (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    efEinsteinResidual b s k e d dd 0 2=efEinsteinVZ b s k e d dd:=by
  simp [efEinsteinResidual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,efPhysicalVariationJet,efUnscaledH,efUnscaledHD,
    efUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,efMetricPert,
    invariantMetricMatrix,efFieldBackground,efFieldPert,efGaugePartialJet,
    invariantMaxwellVector,efWave,mm,EFCovariant.trans,trace,Fin.sum_univ_four,efEinsteinVZ]
  field_simp [a0,x0]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
