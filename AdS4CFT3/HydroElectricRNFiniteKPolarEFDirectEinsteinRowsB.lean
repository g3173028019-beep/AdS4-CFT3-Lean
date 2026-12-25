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

def efEinsteinUZ (b:Background) (s k:ℂ) (e d dd:EFComponents):ℂ:=
  e.vu*(k*(1/(b.x^1)))+
  e.uu*(((-1/2)*k*s) + ((1/4)*b.fp*k) + (-1*b.f*k*(1/(b.x^1))))+
  e.gaugeU*(-2*k*(b.x^2))+
  d.vu*((1/2)*k)+
  d.vz*(1/(b.x^1))+
  dd.vz*(-1/2)

lemma efEinstein_uz_direct (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    efEinsteinResidual b s k e d dd 1 2=efEinsteinUZ b s k e d dd:=by
  simp [efEinsteinResidual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,efPhysicalVariationJet,efUnscaledH,efUnscaledHD,
    efUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,efMetricPert,
    invariantMetricMatrix,efFieldBackground,efFieldPert,efGaugePartialJet,
    invariantMaxwellVector,efWave,mm,EFCovariant.trans,trace,Fin.sum_univ_four,efEinsteinUZ]
  field_simp [a0,x0]
  ring

def efEinsteinZZ (b:Background) (s k:ℂ) (e d dd:EFComponents):ℂ:=
  e.vv*(3*(1/(b.x^2)))+
  e.vu*((k^2) + (-6*b.f*(1/(b.x^2))) + (-2*b.a*(b.x^2)) + (2*b.fp*(1/(b.x^1))))+
  e.uu*((3*(b.f^2)*(1/(b.x^2))) + ((-1/2)*b.f*(k^2)) + (b.a*b.f*(b.x^2)) + ((1/2)*b.f*s*(1/(b.x^1))) + ((-3/2)*b.f*b.fp*(1/(b.x^1))))+
  e.vz*(3*k*(1/(b.x^1)))+
  e.gaugeU*(-2*s*(b.x^2))+
  d.vv*(-1*(1/(b.x^1)))+
  d.vu*(b.f*(1/(b.x^1)))+
  d.uu*((-1/2)*(b.f^2)*(1/(b.x^1)))+
  d.vz*(-1*k)+
  d.gaugeV*(2*(b.x^2))

lemma efEinstein_zz_direct (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    efEinsteinResidual b s k e d dd 2 2=efEinsteinZZ b s k e d dd:=by
  simp [efEinsteinResidual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,efPhysicalVariationJet,efUnscaledH,efUnscaledHD,
    efUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,efMetricPert,
    invariantMetricMatrix,efFieldBackground,efFieldPert,efGaugePartialJet,
    invariantMaxwellVector,efWave,mm,EFCovariant.trans,trace,Fin.sum_univ_four,efEinsteinZZ]
  field_simp [a0,x0]
  ring

def efEinsteinYY (b:Background) (s k:ℂ) (e d dd:EFComponents):ℂ:=
  e.vv*(3*(1/(b.x^2)))+
  e.vu*((-6*b.f*(1/(b.x^2))) + (-2*b.a*(b.x^2)) + (2*b.fp*(1/(b.x^1))))+
  e.uu*((3*(b.f^2)*(1/(b.x^2))) + (b.a*b.f*(b.x^2)) + ((1/2)*b.f*s*(1/(b.x^1))) + ((-3/2)*b.f*b.fp*(1/(b.x^1))))+
  e.vz*(k*(1/(b.x^1)))+
  e.gaugeU*(-2*s*(b.x^2))+
  d.vv*(-1*(1/(b.x^1)))+
  d.vu*(b.f*(1/(b.x^1)))+
  d.uu*((-1/2)*(b.f^2)*(1/(b.x^1)))+
  d.gaugeV*(2*(b.x^2))

lemma efEinstein_yy_direct (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    efEinsteinResidual b s k e d dd 3 3=efEinsteinYY b s k e d dd:=by
  simp [efEinsteinResidual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,efPhysicalVariationJet,efUnscaledH,efUnscaledHD,
    efUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,efMetricPert,
    invariantMetricMatrix,efFieldBackground,efFieldPert,efGaugePartialJet,
    invariantMaxwellVector,efWave,mm,EFCovariant.trans,trace,Fin.sum_univ_four,efEinsteinYY]
  field_simp [a0,x0]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
