import AdS4CFT3.HydroElectricRNDyonicThermalACRegularizedGraph
/-!
# DC values of the genuinely pole-regularized thermoelectric graph

The physical magnetic and electric densities are
B_lab=2μ b and n=2μ c. At unit horizon radius the thermal
work s_ent T=3−μ². The local Ward energy contact is
already removed. The remaining equilibrium magnetic
currents are precisely M_lab=−B_lab and M_Q,lab=B_lab n/2.
The archived stationary orientation R(x,y)=(y,−x) has
B_stat=−B_lab, M_stat=−M_lab and M_Q,stat=−M_Q,lab.
The definition csMagnetization is this oriented magnetic moment,
not a Chern–Simons contact coefficient.

This derives the conventional transport coefficients
from the regularized AC graph by explicit evaluation.
No thermal low-frequency response is separately fitted.
-/
noncomputable section
set_option maxHeartbeats 350000
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

def thermalWork (μ:ℝ):ℂ:=3-(μ:ℂ)^2
def csMagnetization (μ b:ℝ):ℂ:= -2*(μ:ℂ)*(b:ℂ)
def thermalMagnetization (μ c b:ℝ):ℂ:=2*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)

def transportJX (μ c b:ℝ) (s G Ex Ey Zx Zy:ℂ):ℂ:=
  rawJX μ c b s G Ex Ey Zx Zy-csMagnetization μ b*Zy
def transportJY (μ c b:ℝ) (s G Ex Ey Zx Zy:ℂ):ℂ:=
  rawJY μ c b s G Ex Ey Zx Zy+csMagnetization μ b*Zx
def transportQX (μ c b:ℝ) (s G Iq Ex Ey Zx Zy:ℂ):ℂ:=
  rawHeatX μ c b s G Iq Ex Ey Zx Zy-csMagnetization μ b*Ey-2*thermalMagnetization μ c b*Zy
def transportQY (μ c b:ℝ) (s G Iq Ex Ey Zx Zy:ℂ):ℂ:=
  rawHeatY μ c b s G Iq Ex Ey Zx Zy+csMagnetization μ b*Ex+2*thermalMagnetization μ c b*Zx

lemma gamma_ne {μ:ℝ} (μ0:μ≠0):γ μ≠0:=by
  unfold γ
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (ofReal_ne_zero.mpr μ0))) (enthalpy_ne μ)

lemma gamma_thermal_ratio {μ:ℝ} (μ0:μ≠0):
    2*(μ:ℂ)*(1/γ μ-1)=thermalWork μ/(2*(μ:ℂ)):=by
  have m:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  unfold γ thermalWork w
  field_simp [m,enthalpy_ne μ]
  ring

lemma gamma_thermal_diagonal {μ:ℝ} (μ0:μ≠0):
    w μ*(1-γ μ)^2/γ μ=(thermalWork μ)^2/(4*(μ:ℂ)^2):=by
  have m:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  have E: w μ*(1-γ μ)=thermalWork μ:=by
    unfold thermalWork
    have H:=gamma_enthalpy μ
    unfold w at *
    linear_combination (norm:=ring) -H
  have H:=gamma_enthalpy μ
  field_simp [gamma_ne μ0,m]
  rw [←E]
  linear_combination (norm:=ring) -(w μ)*(1-γ μ)^2*H

lemma dc_den_value (μ c b:ℝ):
    denom c b 0 (-(γ μ))=(b:ℂ)^2*(γ μ)^2:=by simp [denom]

lemma dc_raw_charge {μ b:ℝ} (μ0:μ≠0) (b0:b≠0) (c:ℝ) (Ex Ey Zx Zy:ℂ):
    rawJX μ c b 0 (-(γ μ)) Ex Ey Zx Zy=
      -(c:ℂ)/(b:ℂ)*Ey+2*(μ:ℂ)/(b:ℂ)*((c:ℂ)^2-1/γ μ)*Zy∧
    rawJY μ c b 0 (-(γ μ)) Ex Ey Zx Zy=
      (c:ℂ)/(b:ℂ)*Ex-2*(μ:ℂ)/(b:ℂ)*((c:ℂ)^2-1/γ μ)*Zx:=by
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  unfold rawJX rawJY
  rw [dc_den_value]
  constructor <;>field_simp [B,gamma_ne μ0] <;>ring

lemma dc_raw_energy {μ b:ℝ} (μ0:μ≠0) (b0:b≠0) (c:ℝ) (Ex Ey Zx Zy:ℂ):
    rawEnergyX μ c b 0 (-(γ μ)) ((1-γ μ)^2) Ex Ey Zx Zy=
      -2*(μ:ℂ)/((b:ℂ)*γ μ)*Ey+
        4*(μ:ℂ)^2*(c:ℂ)*(γ μ-1)/((b:ℂ)*(γ μ)^2)*Zy+
        w μ*(1-γ μ)^2/γ μ*Zx∧
    rawEnergyY μ c b 0 (-(γ μ)) ((1-γ μ)^2) Ex Ey Zx Zy=
      2*(μ:ℂ)/((b:ℂ)*γ μ)*Ex-
        4*(μ:ℂ)^2*(c:ℂ)*(γ μ-1)/((b:ℂ)*(γ μ)^2)*Zx+
        w μ*(1-γ μ)^2/γ μ*Zy:=by
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  unfold rawEnergyX rawEnergyY energyReg normElectric
  rw [dc_den_value]
  constructor <;>field_simp [B,gamma_ne μ0] <;>ring

lemma dc_charge_transport {μ b:ℝ} (μ0:μ≠0) (b0:b≠0) {c:ℝ} (angle:c^2+b^2=1)
    (Ex Ey Zx Zy:ℂ):
    transportJX μ c b 0 (-(γ μ)) Ex Ey Zx Zy=
      -(c:ℂ)/(b:ℂ)*Ey-thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zy∧
    transportJY μ c b 0 (-(γ μ)) Ex Ey Zx Zy=
      (c:ℂ)/(b:ℂ)*Ex+thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zx:=by
  have A:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  obtain ⟨X,Y⟩:=dc_raw_charge μ0 b0 c Ex Ey Zx Zy
  unfold transportJX transportJY csMagnetization
  rw [X,Y]
  have W:thermalWork μ/(2*(μ:ℂ)*(b:ℂ))=
      (2*(μ:ℂ)*(1/γ μ-1))/(b:ℂ):=by
    rw [gamma_thermal_ratio μ0]
    ring
  rw [W]
  constructor
  · field_simp [B,gamma_ne μ0]
    linear_combination (norm:=ring) 2*(μ:ℂ)*γ μ*Zy*A
  · field_simp [B,gamma_ne μ0]
    linear_combination (norm:=ring) -2*(μ:ℂ)*γ μ*Zx*A

lemma dc_heat_hall_coefficient {μ b:ℝ} (μ0:μ≠0) (b0:b≠0) {c:ℝ} (angle:c^2+b^2=1):
    4*(μ:ℂ)^2*(c:ℂ)*(γ μ-1)/((b:ℂ)*(γ μ)^2)
      -2*(μ:ℂ)*(c:ℂ)*(2*(μ:ℂ)/(b:ℂ)*((c:ℂ)^2-1/γ μ))
      -4*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)=
      -(c:ℂ)/(b:ℂ)*(thermalWork μ)^2/(4*(μ:ℂ)^2):=by
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  have M:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  have A:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  have W:(thermalWork μ)^2/(4*(μ:ℂ)^2)=(2*(μ:ℂ)*(1/γ μ-1))^2:=by
    rw [gamma_thermal_ratio μ0]
    field_simp [M]
    ring
  rw [show -(c:ℂ)/(b:ℂ)*(thermalWork μ)^2/(4*(μ:ℂ)^2)=
    -(c:ℂ)/(b:ℂ)*((thermalWork μ)^2/(4*(μ:ℂ)^2)) by ring, W]
  field_simp [B,gamma_ne μ0]
  linear_combination (norm:=ring) -4*(c:ℂ)*(γ μ)^2*A

theorem dc_heat_transport {μ b:ℝ} (μ0:μ≠0) (b0:b≠0) {c:ℝ} (angle:c^2+b^2=1)
    (Ex Ey Zx Zy:ℂ):
    transportQX μ c b 0 (-(γ μ)) ((1-γ μ)^2) Ex Ey Zx Zy=
      -thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Ey+
        (thermalWork μ)^2/(4*(μ:ℂ)^2)*Zx-
        (c:ℂ)/(b:ℂ)*(thermalWork μ)^2/(4*(μ:ℂ)^2)*Zy∧
    transportQY μ c b 0 (-(γ μ)) ((1-γ μ)^2) Ex Ey Zx Zy=
      thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Ex+
        (thermalWork μ)^2/(4*(μ:ℂ)^2)*Zy+
        (c:ℂ)/(b:ℂ)*(thermalWork μ)^2/(4*(μ:ℂ)^2)*Zx:=by
  obtain ⟨J,K⟩:=dc_raw_charge μ0 b0 c Ex Ey Zx Zy
  obtain ⟨P,Q⟩:=dc_raw_energy μ0 b0 c Ex Ey Zx Zy
  have H:=dc_heat_hall_coefficient μ0 b0 angle
  have D:=gamma_thermal_diagonal μ0
  have A:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  have C: -2*(μ:ℂ)/((b:ℂ)*γ μ)+2*(μ:ℂ)*(c:ℂ)^2/(b:ℂ)+2*(μ:ℂ)*(b:ℂ)=
      -thermalWork μ/(2*(μ:ℂ)*(b:ℂ)):=by
    rw [show -thermalWork μ/(2*(μ:ℂ)*(b:ℂ))=-(thermalWork μ/(2*(μ:ℂ)*(b:ℂ))) by ring,
      show thermalWork μ/(2*(μ:ℂ)*(b:ℂ))=(2*(μ:ℂ)*(1/γ μ-1))/(b:ℂ) by rw [gamma_thermal_ratio μ0];ring]
    field_simp [B,gamma_ne μ0]
    linear_combination (norm:=ring) γ μ*A
  unfold transportQX transportQY rawHeatX rawHeatY csMagnetization thermalMagnetization
  rw [J,K,P,Q,D]
  constructor
  · linear_combination (norm:=ring) Ey*C+Zy*H
  · linear_combination (norm:=ring) -Ex*C-Zx*H

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
