import AdS4CFT3.HydroElectricRNHomogeneousEFRadialEquation
/-! Actual homogeneous temporal Einstein equation. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
open EFCovariant

lemma residual_vz (b:Background) (s:ℂ) (e d dd:Fields)
    (a0:b.a≠0) (x0:b.x≠0) (F:RNBlackeningIdentity b):
    residual b s e d dd 0 2=b.f*radialVector b d dd+s/2*(d.B-4*b.x^2*e.L):=by
  have E:residual b s e d dd 0 2=
      e.B*(-b.a*b.x^2-3*b.f/b.x^2+b.fp/b.x+3/b.x^2)+
      d.B*(b.f/b.x+s/2)-dd.B*b.f/2-2*e.L*s*b.x^2+2*d.L*b.f*b.x^2:=by
    simp [residual,EinsteinVar,RicVar,gammaVarD,gammaVar,gamma,
      inverseVarD,inverseVar,inverseD,lower,lowerD,stressVar,squareFVar,squareF,
      efPhysicalMetricJet,variation,h,hd,hdd,barEF,barEFD,barEFDD,barredEFInverse,
      metric,fieldPert,gaugePartial,gauge,wave,efFieldBackground,mm,EFCovariant.trans,
      trace,Fin.sum_univ_four]
    field_simp [a0,x0]
    ring
  rw [E]
  have X: -b.a*b.x^2-3*b.f/b.x^2+b.fp/b.x+3/b.x^2=0:=by
    unfold RNBlackeningIdentity at F
    field_simp [x0]
    linear_combination (norm:=ring) F
  rw [X]
  unfold radialVector
  ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
