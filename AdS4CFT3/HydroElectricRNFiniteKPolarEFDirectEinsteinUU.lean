import AdS4CFT3.HydroElectricRNFiniteKPolarEFCovariantPhysicalJet
/-!
# Direct null-radial EF Einstein constraint

The full covariant component E_uu is evaluated in the regular
physical EF gauge. The trace-reversed Maxwell variation is
included. This expression is obtained from the non-diagonal
inverse, full differentiated connection and mixed Fourier
metric partials; it does not come from a coordinate-transformed
Schwarzschild component equation.
-/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFCovariant

def efEinsteinUU (b:Background) (s k:ℂ) (e d:EFComponents):ℂ:=
  2*d.vu/b.x+
  e.uu*(b.a*b.x^2-3*b.f/b.x^2+b.fp/b.x-b.fpp/2-k^2/2-s/b.x+3/b.x^2)-
  d.uu*b.f/b.x

lemma efEinstein_uu_direct (b:Background) (s k:ℂ) (e d dd:EFComponents)
    (a0:b.a≠0) (x0:b.x≠0):
    efEinsteinResidual b s k e d dd 1 1=efEinsteinUU b s k e d:=by
  simp [efEinsteinResidual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,efPhysicalVariationJet,efUnscaledH,efUnscaledHD,
    efUnscaledHDD,barEF,barEFD,barEFDD,barredEFInverse,efMetricPert,
    invariantMetricMatrix,efFieldBackground,efFieldPert,efGaugePartialJet,
    invariantMaxwellVector,efWave,mm,EFCovariant.trans,trace,Fin.sum_univ_four,efEinsteinUU]
  field_simp [a0,x0]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
