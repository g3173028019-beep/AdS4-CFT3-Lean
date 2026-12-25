import AdS4CFT3.HydroElectricRNDyonicThermalACDCValues
/-!
# Explicit old stationary transport interface and unit calibration

The archived stationary theorem
DyonicEquilibrium.CompactDC.Dictionary.physical_transport
gives the two magnetization-subtracted horizon transport
rows, in the orientation R(x,y)=(y,−x). Here we expose those
rows as *explicit hypotheses*, without importing the large
archived radial dependency chain.

The independent actual AC calculation has n=2μc,
magnetic field B_stat=−2μb (the lab source graph uses the
opposite Hodge label), and unit-horizon entropy-temperature
work θ=3−μ². The comparison below is a checked conditional
identity with that precise stationary interface. It is not
a new proof of the archived stationary radial equations.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

def physicalN (μ c:ℝ):ℝ:=2*μ*c
def physicalB (μ b:ℝ):ℝ:= -2*μ*b
def stationaryTheta (μ:ℝ):ℝ:=3-μ^2
def stationaryR (E:ℂ):ℂ:= -I*E

lemma thermal_background_charge (μ:ℝ) {c b:ℝ} (angle:c^2+b^2=1):
    (physicalN μ c)^2+(physicalB μ b)^2=4*μ^2:=by
  unfold physicalN physicalB
  linear_combination (norm:=ring) (4*μ^2)*angle

/-- The unit-horizon equilibrium data in the precise archived
normalization, evaluated before using the stationary rows:
m=1+(n²+B²)/4, energy=2m, mechanical stress=m,
s_ent T=3−(n²+B²)/4, M=−B, M_Q=B n/2. -/
theorem thermal_unit_background_calibration (μ:ℝ) {c b:ℝ} (angle:c^2+b^2=1):
    let n:=physicalN μ c
    let B:=physicalB μ b
    let m:=1+(n^2+B^2)/4
    ((2*m+m:ℝ):ℂ)=w μ∧
    3-(n^2+B^2)/4=stationaryTheta μ∧
    (n:ℂ)=2*(μ:ℂ)*(c:ℂ)∧
    ((-B:ℝ):ℂ)= -csMagnetization μ b∧
    ((B*n/2:ℝ):ℂ)= -thermalMagnetization μ c b:=by
  dsimp only
  rw [thermal_background_charge μ angle]
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold w;push_cast;ring
  · unfold stationaryTheta;ring
  · unfold physicalN;push_cast;rfl
  · unfold physicalB csMagnetization;push_cast;ring
  · unfold physicalB physicalN thermalMagnetization;push_cast;ring

lemma stationary_coefficients {μ c b:ℝ} (μ0:μ≠0) (b0:b≠0) (angle:c^2+b^2=1):
    let n:=physicalN μ c
    let B:=physicalB μ b
    let θ:=stationaryTheta μ
    ((n/B:ℝ):ℂ)= -(c:ℂ)/(b:ℂ)∧
    ((θ/B:ℝ):ℂ)= -thermalWork μ/(2*(μ:ℂ)*(b:ℂ))∧
    ((θ^2/(n^2+B^2):ℝ):ℂ)=(thermalWork μ)^2/(4*(μ:ℂ)^2):=by
  have mc:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  have bc:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  dsimp only
  rw [thermal_background_charge μ angle]
  unfold physicalN physicalB stationaryTheta thermalWork
  push_cast
  refine ⟨?_,?_,rfl⟩
  · field_simp [mc,bc] <;>ring
  · ring

lemma stationary_R_components (E:ℂ):stationaryR E=(E.im:ℂ)-I*(E.re:ℂ):=by
  apply Complex.ext <;>simp [stationaryR,mul_re,mul_im]

theorem actual_DC_matches_stationary_rows {μ c b:ℝ} (μ0:μ≠0) (b0:b≠0) (angle:c^2+b^2=1)
    (E Z J Q:ℂ)
    (Jrow:J=((physicalN μ c/physicalB μ b:ℝ):ℂ)*stationaryR E+
      ((stationaryTheta μ/physicalB μ b:ℝ):ℂ)*stationaryR Z)
    (Qrow:Q=((stationaryTheta μ/physicalB μ b:ℝ):ℂ)*stationaryR E+
      (((stationaryTheta μ)^2:ℝ):ℂ)/(((physicalN μ c)^2+(physicalB μ b)^2:ℝ):ℂ)*
        (Z+((physicalN μ c/physicalB μ b:ℝ):ℂ)*stationaryR Z)):
    let Ex:ℂ:=(E.re:ℂ)
    let Ey:ℂ:=(E.im:ℂ)
    let Zx:ℂ:=(Z.re:ℂ)
    let Zy:ℂ:=(Z.im:ℂ)
    transportJX μ c b 0 (-(γ μ)) Ex Ey Zx Zy+
      I*transportJY μ c b 0 (-(γ μ)) Ex Ey Zx Zy=J∧
    transportQX μ c b 0 (-(γ μ)) ((1-γ μ)^2) Ex Ey Zx Zy+
      I*transportQY μ c b 0 (-(γ μ)) ((1-γ μ)^2) Ex Ey Zx Zy=Q:=by
  let Ex:ℂ:=(E.re:ℂ)
  let Ey:ℂ:=(E.im:ℂ)
  let Zx:ℂ:=(Z.re:ℂ)
  let Zy:ℂ:=(Z.im:ℂ)
  obtain ⟨N,B,K⟩:=stationary_coefficients μ0 b0 angle
  have Kc:(((stationaryTheta μ)^2:ℝ):ℂ)/(((physicalN μ c)^2+(physicalB μ b)^2:ℝ):ℂ)=
      (thermalWork μ)^2/(4*(μ:ℂ)^2):=by
    rw [←ofReal_div]
    exact K
  obtain ⟨JX,JY⟩:=dc_charge_transport μ0 b0 angle Ex Ey Zx Zy
  obtain ⟨QX,QY⟩:=dc_heat_transport μ0 b0 angle Ex Ey Zx Zy
  rw [N,B] at Jrow
  rw [N,B,Kc] at Qrow
  rw [stationary_R_components E,stationary_R_components Z] at Jrow Qrow
  have Zc:Z=Zx+I*Zy:=by
    unfold Zx Zy
    simpa [mul_comm I] using (Complex.re_add_im Z).symm
  change _+I*_ = J∧_+I*_ = Q
  rw [JX,JY,QX,QY,Jrow,Qrow]
  constructor
  · unfold Ex Ey Zx Zy
    ring
  · linear_combination (norm:=ring) -(thermalWork μ)^2/(4*(μ:ℂ)^2)*Zc

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
