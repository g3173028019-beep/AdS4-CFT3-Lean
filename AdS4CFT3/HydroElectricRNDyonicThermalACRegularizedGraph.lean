import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-!
# Exact regularized homogeneous AC thermoelectric graph in physical units

Set a=μ² for the electric representative, physical n=2μc,
physical magnetic magnitude with oriented lab sign B_lab=2μb, and
enthalpy w=3(1+μ²). The archived stationary convention has
R(x,y)=(y,−x), so its B_stat=−B_lab.
The actual heat source uses metric B_i=ζ_i/(−s) and
normalized electric e_i=E_i/2−μc ζ_i. A mixed covariant
momentum P_i=T^t_i is not the energy current: the latter
is P_i−w B_i. The contact wB_i is essential to cancel the
spurious thermal 1/s pole at finite magnetic field.

This file is the exact frequency algebra of that dictionary,
with G and the true pole-subtracted optical coefficient Iq
kept as inputs. The subsequent physical module supplies
the already verified homogeneous radial solution, BY
momentum and true Wronskian value of Iq.
-/
noncomputable section
set_option maxHeartbeats 350000
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

def w (μ:ℝ):ℂ:=3*(1+(μ:ℂ)^2)
def γ (μ:ℝ):ℂ:=4*(μ:ℂ)^2/w μ
def denom (c b:ℝ) (s G:ℂ):ℂ:=(c:ℂ)^2*s^2+(b:ℂ)^2*G^2

def normElectric (μ c:ℝ) (E Z:ℂ):ℂ:=E/2-(μ:ℂ)*(c:ℂ)*Z
def metricSource (s Z:ℂ):ℂ:=Z/(-s)

def rawJX (μ c b:ℝ) (s G Ex Ey Zx Zy:ℂ):ℂ:=
  (-s*G*(Ex-2*(μ:ℂ)*(c:ℂ)*Zx)+(c:ℂ)*(b:ℂ)*(s^2-G^2)*(Ey-2*(μ:ℂ)*(c:ℂ)*Zy)+
    2*(c:ℂ)*(μ:ℂ)*s*Zx+2*(b:ℂ)*(μ:ℂ)*G*Zy)/denom c b s G
def rawJY (μ c b:ℝ) (s G Ex Ey Zx Zy:ℂ):ℂ:=
  (-s*G*(Ey-2*(μ:ℂ)*(c:ℂ)*Zy)-(c:ℂ)*(b:ℂ)*(s^2-G^2)*(Ex-2*(μ:ℂ)*(c:ℂ)*Zx)+
    2*(c:ℂ)*(μ:ℂ)*s*Zy-2*(b:ℂ)*(μ:ℂ)*G*Zx)/denom c b s G

def energyReg (μ c b:ℝ) (s G Iq:ℂ):ℂ:=
  w μ*((c:ℂ)^2*s-(b:ℂ)^2*G*Iq)/denom c b s G
def rawEnergyX (μ c b:ℝ) (s G Iq Ex Ey Zx Zy:ℂ):ℂ:=
  4*(μ:ℂ)*((c:ℂ)*s*normElectric μ c Ex Zx-(c:ℂ)*(b:ℂ)*(μ:ℂ)*Zy+
    (b:ℂ)*G*normElectric μ c Ey Zy)/denom c b s G+energyReg μ c b s G Iq*Zx
def rawEnergyY (μ c b:ℝ) (s G Iq Ex Ey Zx Zy:ℂ):ℂ:=
  4*(μ:ℂ)*(-(b:ℂ)*G*normElectric μ c Ex Zx+(c:ℂ)*s*normElectric μ c Ey Zy+
    (c:ℂ)*(b:ℂ)*(μ:ℂ)*Zx)/denom c b s G+energyReg μ c b s G Iq*Zy
def rawHeatX (μ c b:ℝ) (s G Iq Ex Ey Zx Zy:ℂ):ℂ:=
  rawEnergyX μ c b s G Iq Ex Ey Zx Zy-2*(μ:ℂ)*(c:ℂ)*rawJX μ c b s G Ex Ey Zx Zy
def rawHeatY (μ c b:ℝ) (s G Iq Ex Ey Zx Zy:ℂ):ℂ:=
  rawEnergyY μ c b s G Iq Ex Ey Zx Zy-2*(μ:ℂ)*(c:ℂ)*rawJY μ c b s G Ex Ey Zx Zy

lemma enthalpy_positive {μ:ℝ}:0<(w μ).re:=by
  unfold w
  norm_num [mul_re,mul_im,pow_two,add_re,add_im]
  nlinarith [sq_nonneg μ]
lemma enthalpy_ne (μ:ℝ):w μ≠0:=by intro z;have P:=enthalpy_positive (μ:=μ);rw [z,zero_re] at P;exact P.false
lemma gamma_enthalpy (μ:ℝ):w μ*γ μ=4*(μ:ℂ)^2:=by unfold γ;field_simp [enthalpy_ne]

def labDen (c b:ℝ) (σ:ℂ):ℂ:=(c:ℂ)^2+(b:ℂ)^2*σ^2
def labHall (c b:ℝ) (σ:ℂ):ℂ:=(c:ℂ)*(b:ℂ)*(1-σ^2)/labDen c b σ
def labX (c b:ℝ) (σ V Bx By ex ey:ℂ):ℂ:=
  ((c:ℂ)*(ex-(b:ℂ)*V*By)-(b:ℂ)*σ*(ey+(b:ℂ)*V*Bx))/labDen c b σ
def labY (c b:ℝ) (σ V Bx By ex ey:ℂ):ℂ:=
  ((b:ℂ)*σ*(ex-(b:ℂ)*V*By)+(c:ℂ)*(ey+(b:ℂ)*V*Bx))/labDen c b σ
def measuredJX (c b:ℝ) (σ V Bx By ex ey:ℂ):ℂ:=
  σ/labDen c b σ*ex+labHall c b σ*ey+(c:ℂ)*V/labDen c b σ*Bx-(b:ℂ)*σ*V/labDen c b σ*By
def measuredJY (c b:ℝ) (σ V Bx By ex ey:ℂ):ℂ:=
  σ/labDen c b σ*ey-labHall c b σ*ex+(b:ℂ)*σ*V/labDen c b σ*Bx+(c:ℂ)*V/labDen c b σ*By

lemma lab_den_identity (c b:ℝ) {s G:ℂ} (s0:s≠0):
    labDen c b (G/(-s))=denom c b s G/s^2:=by
  unfold labDen denom
  field_simp [s0] <;>ring

theorem exact_measured_charge_regularized (μ c b:ℝ) {s G:ℂ} (s0:s≠0)
    (dn:denom c b s G≠0) (Ex Ey Zx Zy:ℂ):
    let σ:=G/(-s)
    let V:=-(μ:ℂ)
    let Bx:=metricSource s Zx
    let By:=metricSource s Zy
    let ex:=normElectric μ c Ex Zx
    let ey:=normElectric μ c Ey Zy
    2*measuredJX c b σ V Bx By ex ey=rawJX μ c b s G Ex Ey Zx Zy∧
    2*measuredJY c b σ V Bx By ex ey=rawJY μ c b s G Ex Ey Zx Zy:=by
  dsimp only
  unfold measuredJX measuredJY labHall rawJX rawJY metricSource normElectric
  rw [lab_den_identity c b s0]
  constructor <;>field_simp [s0,dn] <;>ring

lemma energy_reg_cancellation (μ c b:ℝ) {s G Iq:ℂ} (s0:s≠0) (dn:denom c b s G≠0)
    (Q:G+γ μ= -s*Iq):
    4*(μ:ℂ)^2*(b:ℂ)^2*G/(s*denom c b s G)+w μ/s=energyReg μ c b s G Iq:=by
  have A:=gamma_enthalpy μ
  unfold energyReg
  field_simp [s0,dn]
  rw [show 4*(μ:ℂ)^2=w μ*γ μ from A.symm]
  unfold denom
  linear_combination (norm:=ring) w μ*(b:ℂ)^2*G*Q

theorem exact_measured_energy_regularized (μ c b:ℝ) {s G Iq:ℂ} (s0:s≠0)
    (dn:denom c b s G≠0) (Q:G+γ μ= -s*Iq) (Ex Ey Zx Zy:ℂ):
    let σ:=G/(-s)
    let V:=-(μ:ℂ)
    let Bx:=metricSource s Zx
    let By:=metricSource s Zy
    let ex:=normElectric μ c Ex Zx
    let ey:=normElectric μ c Ey Zy
    (-4*(μ:ℂ)*labX c b σ V Bx By ex ey/(-s)-w μ*Bx=rawEnergyX μ c b s G Iq Ex Ey Zx Zy)∧
    (-4*(μ:ℂ)*labY c b σ V Bx By ex ey/(-s)-w μ*By=rawEnergyY μ c b s G Iq Ex Ey Zx Zy) :=by
  dsimp only
  unfold rawEnergyX rawEnergyY
  rw [←energy_reg_cancellation μ c b s0 dn Q]
  unfold labX labY metricSource
  rw [lab_den_identity c b s0]
  constructor <;>field_simp [s0,dn] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
