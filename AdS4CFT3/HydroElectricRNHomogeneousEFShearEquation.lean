import AdS4CFT3.HydroElectricRNHomogeneousEFRadialEquation
/-! Actual homogeneous tensor Einstein equation. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
open EFCovariant

lemma residual_zz (b:Background) (s:ℂ) (e d dd:Fields)
    (a0:b.a≠0) (x0:b.x≠0) (F:RNBlackeningIdentity b):
    residual b s e d dd 2 2= -shearWave b s e d dd/2:=by
  have E:residual b s e d dd 2 2=
      e.H*(-b.a*b.x^2-3*b.f/b.x^2+b.fp/b.x-s/b.x+3/b.x^2)+
      d.H*(b.f/b.x-b.fp/2+s)-dd.H*b.f/2:=by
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
  have Y: -b.a*b.x^2-3*b.f/b.x^2+b.fp/b.x-s/b.x+3/b.x^2= -s/b.x:=by
    linear_combination (norm:=ring) X
  rw [Y]
  unfold shearWave
  ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous
