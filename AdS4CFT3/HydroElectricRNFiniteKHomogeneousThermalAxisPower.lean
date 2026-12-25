import AdS4CFT3.HydroElectricRNDyonicThermalACAxisPower
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalTransportUV
/-!
# Full physical hot thermoelectric Fourier absorption from the common bulk

The true UV transport matrix with both metric and electric
sources inherits a semidefinite Hermitian real power, not
four unrelated dissipative coefficients. The original
electrically charged optical solution absorbs the power;
the two independent coherent metric displacements
and the real magnetic equilibrium curls contribute
only nondissipative terms on the physical Fourier axis.
-/
noncomputable section
set_option maxHeartbeats 350000
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ExtremalLab BoundaryDuality

theorem actual_hot_thermal_axis_power {a μ:ℝ} (ha:0<a) (hot:a<3)
    (μ0:0<μ) (ma:μ^2=a) {s:ℂ} (axis:s.re=0) (s0:s≠0)
    {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (Ex Ey Zx Zy:ℂ):
    let σ:=opticalGreen a ha.le hot s/(-s)
    let x:=ThermalAC.labX c b σ (-(μ:ℂ)) (ThermalAC.metricSource s Zx)
      (ThermalAC.metricSource s Zy) (ThermalAC.normElectric μ c Ex Zx)
      (ThermalAC.normElectric μ c Ey Zy)
    let y:=ThermalAC.labY c b σ (-(μ:ℂ)) (ThermalAC.metricSource s Zx)
      (ThermalAC.metricSource s Zy) (ThermalAC.normElectric μ c Ex Zx)
      (ThermalAC.normElectric μ c Ey Zy)
    ThermalAC.thermalPower Ex Ey Zx Zy
      (thermoJX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoJY ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQY ha.le hot μ c b Ex Ey Zx Zy s)
      =4*σ.re*(normSq x+normSq y) ∧
    0≤ThermalAC.thermalPower Ex Ey Zx Zy
      (thermoJX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoJY ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQX ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQY ha.le hot μ c b Ex Ey Zx Zy s):=by
  let G:=opticalGreen a ha.le hot s
  let Iq:=hotIncoherentCurve a ha.le hot s
  let σ:=G/(-s)
  let V:=-(μ:ℂ)
  let Bx:=ThermalAC.metricSource s Zx
  let By:=ThermalAC.metricSource s Zy
  let ex:=ThermalAC.normElectric μ c Ex Zx
  let ey:=ThermalAC.normElectric μ c Ey Zy
  let x:=ThermalAC.labX c b σ V Bx By ex ey
  let y:=ThermalAC.labY c b σ V Bx By ex ey
  let jx:=ThermalAC.measuredJX c b σ V Bx By ex ey
  let jy:=ThermalAC.measuredJY c b σ V Bx By ex ey
  have S:s∈closedRight:=by simp [closedRight,axis]
  have pos:0<σ.re:=actual_optical_sigma_positive ha hot S s0
  obtain ⟨_,_,_,EX,EY,JX,JY,PX,PY⟩:=actual_hot_thermal_source_calibration ha hot μ0 ma S s0 angle b0 Ex Ey Zx Zy
  have det:=ext_lab_den_nonzero pos pos angle
  obtain ⟨X,Y,J,K,_,_⟩:=dual_metric_lab_source_graph (V:=V) (Z:=V)
    (W:=0) (T:=0) (M:=0) (N:=0) angle det Bx By ex ey
  rw [←thermalLabOrigX_eq,←thermalLabOrigY_eq] at X Y J K
  rw [←thermalLabCurrentX_eq] at J
  rw [←thermalLabCurrentY_eq] at K
  let R:=rotate c b ⟨x,y,σ*x+(μ:ℂ)*(Zx/s),σ*y+(μ:ℂ)*(Zy/s)⟩
  have ZX:V*Bx=(μ:ℂ)*(Zx/s):=by simp [V,Bx,ThermalAC.metricSource];ring
  have ZY:V*By=(μ:ℂ)*(Zy/s):=by simp [V,By,ThermalAC.metricSource];ring
  have Rx:R.ex=ex:=by simpa only [R,rotate,←ZY] using X
  have Ry:R.ey=ey:=by simpa only [R,rotate,←ZX] using Y
  have RJ:R.jx=jx:=by simpa only [R,rotate,←ZX,jx] using J
  have RK:R.jy=jy:=by simpa only [R,rotate,←ZY,jy] using K
  have w:( (3*(1+μ^2):ℝ):ℂ)=ThermalAC.w μ:=by push_cast;rfl
  have m:((-2*μ*b:ℝ):ℂ)=ThermalAC.csMagnetization μ b:=by push_cast;rfl
  have mq:((2*μ^2*c*b:ℝ):ℂ)=ThermalAC.thermalMagnetization μ c b:=by push_cast;rfl
  have Ux:4*(μ:ℂ)*(x/s)+ThermalAC.w μ*(Zx/s)=ThermalAC.rawEnergyX μ c b s G Iq Ex Ey Zx Zy:=by
    change -4*(μ:ℂ)*x/(-s)-ThermalAC.w μ*Bx=_ at PX
    rw [←PX]
    simp [Bx,ThermalAC.metricSource]
    ring
  have Uy:4*(μ:ℂ)*(y/s)+ThermalAC.w μ*(Zy/s)=ThermalAC.rawEnergyY μ c b s G Iq Ex Ey Zx Zy:=by
    change -4*(μ:ℂ)*y/(-s)-ThermalAC.w μ*By=_ at PY
    rw [←PY]
    simp [By,ThermalAC.metricSource]
    ring
  have H:=ThermalAC.true_axis_thermal_power μ (3*(1+μ^2)) (-2*μ*b) (2*μ^2*c*b) angle axis σ x y Zx Zy
  dsimp only at H
  change ThermalAC.thermalPower (2*R.ex+2*(μ:ℂ)*(c:ℂ)*Zx)
    (2*R.ey+2*(μ:ℂ)*(c:ℂ)*Zy) Zx Zy
    (2*R.jx-((-2*μ*b:ℝ):ℂ)*Zy)
    (2*R.jy+((-2*μ*b:ℝ):ℂ)*Zx)
    (4*(μ:ℂ)*(x/s)+((3*(1+μ^2):ℝ):ℂ)*(Zx/s)-2*(μ:ℂ)*(c:ℂ)*(2*R.jx)-
      ((-2*μ*b:ℝ):ℂ)*(2*R.ey+2*(μ:ℂ)*(c:ℂ)*Zy)-2*((2*μ^2*c*b:ℝ):ℂ)*Zy)
    (4*(μ:ℂ)*(y/s)+((3*(1+μ^2):ℝ):ℂ)*(Zy/s)-2*(μ:ℂ)*(c:ℂ)*(2*R.jy)+
      ((-2*μ*b:ℝ):ℂ)*(2*R.ex+2*(μ:ℂ)*(c:ℂ)*Zx)+2*((2*μ^2*c*b:ℝ):ℂ)*Zx)=_ at H
  change 2*ex+2*(μ:ℂ)*(c:ℂ)*Zx=Ex at EX
  change 2*ey+2*(μ:ℂ)*(c:ℂ)*Zy=Ey at EY
  change 2*jx=ThermalAC.rawJX μ c b s G Ex Ey Zx Zy at JX
  change 2*jy=ThermalAC.rawJY μ c b s G Ex Ey Zx Zy at JY
  rw [Rx,Ry,RJ,RK,EX,EY,JX,JY,w,m,mq,Ux,Uy] at H
  exact ⟨H, H.symm ▸ ThermalAC.axis_absorption_nonnegative pos x y⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
