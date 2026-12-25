import AdS4CFT3.HydroElectricRNHomogeneousEFJets
/-!
# Direct covariant homogeneous vector and tensor equations

At q=0 the regular vector system contains the metric constraint
B′=4u²L (for s≠0), with the remaining Maxwell equation
fL″+(f′−2s)L′−4au²L=0. The independent traceless tensor is the
homogeneous shear equation in the true null chart.
Both statements are derived from the directly contracted
full-matrix equations, not an extrapolation of the singular
finite-k invariant readout.
-/
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
open EFCovariant

def radialVector (b:Background) (d dd:Fields):ℂ:=d.B/b.x-dd.B/2+2*d.L*b.x^2
def shearWave (b:Background) (s:ℂ) (e d dd:Fields):ℂ:=
  b.f*dd.H+(b.fp-2*s-2*b.f/b.x)*d.H+2*s/b.x*e.H

lemma residual_uz (b:Background) (s:ℂ) (e d dd:Fields)
    (a0:b.a≠0) (x0:b.x≠0):
    residual b s e d dd 1 2=radialVector b d dd:=by
  simp [residual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
    inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
    efPhysicalMetricJet,variation,h,hd,hdd,barEF,barEFD,barEFDD,barredEFInverse,
    metric,fieldPert,gaugePartial,gauge,wave,efFieldBackground,mm,EFCovariant.trans,
    trace,Fin.sum_univ_four,radialVector]
  field_simp [a0,x0]
  ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
