import AdS4CFT3.HydroElectricRNDyonicThermalACDCValues
/-!
# Genuine thermoelectric source inversion at zero electric current

The open-circuit condition acts on the two *actual*
magnetization-subtracted electric rows. Their electric block
is the isotropic Hodge-rotated optical matrix
[[l,h],[-h,l]], where h uses the x-current/y-source orientation.
The determinant is the dual-angle denominator divided by the
original denominator. At nonzero density and magnetic field
both extend to a nonzero value at s=0. This is the exact
Schur complement needed before taking a measured thermal
conductivity, not the fixed-electric-field heat matrix.
-/
noncomputable section
set_option maxHeartbeats 350000
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

def electricalL (c b:ℝ) (s G:ℂ):ℂ:= -s*G/denom c b s G
def electricalH (c b:ℝ) (s G:ℂ):ℂ:=(c:ℂ)*(b:ℂ)*(s^2-G^2)/denom c b s G
def electricalDet (c b:ℝ) (s G:ℂ):ℂ:=(electricalL c b s G)^2+(electricalH c b s G)^2
def thermalDriveX (μ c b:ℝ) (s G Zx Zy:ℂ):ℂ:=transportJX μ c b s G 0 0 Zx Zy
def thermalDriveY (μ c b:ℝ) (s G Zx Zy:ℂ):ℂ:=transportJY μ c b s G 0 0 Zx Zy

theorem actual_electrical_block (μ c b:ℝ) (s G Ex Ey Zx Zy:ℂ):
    transportJX μ c b s G Ex Ey Zx Zy=
      electricalL c b s G*Ex+electricalH c b s G*Ey+thermalDriveX μ c b s G Zx Zy∧
    transportJY μ c b s G Ex Ey Zx Zy=
      -electricalH c b s G*Ex+electricalL c b s G*Ey+thermalDriveY μ c b s G Zx Zy:=by
  unfold thermalDriveX thermalDriveY transportJX transportJY electricalL electricalH rawJX rawJY
  constructor <;>ring

theorem electrical_det_dual_angle {c b:ℝ} (angle:c^2+b^2=1) {s G:ℂ}
    (D:denom c b s G≠0):
    electricalDet c b s G=denom b c s G/denom c b s G:=by
  have A:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  unfold electricalDet electricalL electricalH
  field_simp [D]
  unfold denom
  have E:((c:ℂ)^2+(b:ℂ)^2)^2=1:=by rw [A];norm_num
  linear_combination (norm:=ring) -(s*G)^2*E

def openE_X (μ c b:ℝ) (s G Zx Zy:ℂ):ℂ:=
  (-electricalL c b s G*thermalDriveX μ c b s G Zx Zy+
    electricalH c b s G*thermalDriveY μ c b s G Zx Zy)/electricalDet c b s G
def openE_Y (μ c b:ℝ) (s G Zx Zy:ℂ):ℂ:=
  (-electricalH c b s G*thermalDriveX μ c b s G Zx Zy-
    electricalL c b s G*thermalDriveY μ c b s G Zx Zy)/electricalDet c b s G

theorem actual_open_circuit_unique (μ c b:ℝ) {s G:ℂ}
    (D:electricalDet c b s G≠0) (Ex Ey Zx Zy:ℂ):
    (transportJX μ c b s G Ex Ey Zx Zy=0∧transportJY μ c b s G Ex Ey Zx Zy=0)↔
      Ex=openE_X μ c b s G Zx Zy∧Ey=openE_Y μ c b s G Zx Zy:=by
  obtain ⟨X,Y⟩:=actual_electrical_block μ c b s G Ex Ey Zx Zy
  rw [X,Y]
  let l:=electricalL c b s G
  let h:=electricalH c b s G
  let z:=thermalDriveX μ c b s G Zx Zy
  let q:=thermalDriveY μ c b s G Zx Zy
  have d:l^2+h^2≠0:=D
  unfold openE_X openE_Y
  change (l*Ex+h*Ey+z=0∧ -h*Ex+l*Ey+q=0)↔
    Ex=(-l*z+h*q)/(l^2+h^2)∧Ey=(-h*z-l*q)/(l^2+h^2)
  constructor
  · rintro ⟨P,Q⟩
    refine ⟨(eq_div_iff d).mpr ?_,(eq_div_iff d).mpr ?_⟩
    · linear_combination (norm:=ring) l*P-h*Q
    · linear_combination (norm:=ring) h*P+l*Q
  · rintro ⟨P,Q⟩
    rw [P,Q]
    constructor <;>field_simp [d] <;>ring

lemma dc_electrical_block {μ c b:ℝ} (μ0:μ≠0) (b0:b≠0):
    electricalL c b 0 (-(γ μ))=0∧electricalH c b 0 (-(γ μ))= -(c:ℂ)/(b:ℂ):=by
  unfold electricalL electricalH
  rw [dc_den_value]
  refine ⟨by simp,?_⟩
  field_simp [ofReal_ne_zero.mpr b0,gamma_ne μ0]
  ring

theorem dc_open_electric {μ c b:ℝ} (μ0:μ≠0) (c0:c≠0) (b0:b≠0) (angle:c^2+b^2=1) (Zx Zy:ℂ):
    openE_X μ c b 0 (-(γ μ)) Zx Zy= -thermalWork μ/(2*(μ:ℂ)*(c:ℂ))*Zx∧
    openE_Y μ c b 0 (-(γ μ)) Zx Zy= -thermalWork μ/(2*(μ:ℂ)*(c:ℂ))*Zy:=by
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  have C:(c:ℂ)≠0:=ofReal_ne_zero.mpr c0
  have M:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0
  obtain ⟨L,H⟩:=dc_electrical_block (c:=c) μ0 b0
  obtain ⟨X,Y⟩:=dc_charge_transport μ0 b0 angle 0 0 Zx Zy
  unfold openE_X openE_Y electricalDet thermalDriveX thermalDriveY
  rw [L,H,X,Y]
  constructor <;>field_simp [B,C,M] <;>ring

def openQX (μ c b:ℝ) (s G Iq Zx Zy:ℂ):ℂ:=
  transportQX μ c b s G Iq (openE_X μ c b s G Zx Zy) (openE_Y μ c b s G Zx Zy) Zx Zy
def openQY (μ c b:ℝ) (s G Iq Zx Zy:ℂ):ℂ:=
  transportQY μ c b s G Iq (openE_X μ c b s G Zx Zy) (openE_Y μ c b s G Zx Zy) Zx Zy

theorem dc_measured_open_heat {μ c b:ℝ} (μ0:μ≠0) (c0:c≠0) (b0:b≠0) (angle:c^2+b^2=1) (Zx Zy:ℂ):
    openQX μ c b 0 (-(γ μ)) ((1-γ μ)^2) Zx Zy=
      (thermalWork μ)^2/(4*(μ:ℂ)^2)*(Zx+(b:ℂ)/(c:ℂ)*Zy)∧
    openQY μ c b 0 (-(γ μ)) ((1-γ μ)^2) Zx Zy=
      (thermalWork μ)^2/(4*(μ:ℂ)^2)*(Zy-(b:ℂ)/(c:ℂ)*Zx):=by
  obtain ⟨X,Y⟩:=dc_open_electric μ0 c0 b0 angle Zx Zy
  unfold openQX openQY
  rw [X,Y]
  obtain ⟨P,Q⟩:=dc_heat_transport μ0 b0 angle
    (-thermalWork μ/(2*(μ:ℂ)*(c:ℂ))*Zx) (-thermalWork μ/(2*(μ:ℂ)*(c:ℂ))*Zy) Zx Zy
  rw [P,Q]
  have A:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  constructor
  · field_simp [ofReal_ne_zero.mpr μ0,ofReal_ne_zero.mpr c0,ofReal_ne_zero.mpr b0]
    linear_combination (norm:=ring) -4*(thermalWork μ)^2*Zy*A
  · field_simp [ofReal_ne_zero.mpr μ0,ofReal_ne_zero.mpr c0,ofReal_ne_zero.mpr b0]
    linear_combination (norm:=ring) 4*(thermalWork μ)^2*Zx*A

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
