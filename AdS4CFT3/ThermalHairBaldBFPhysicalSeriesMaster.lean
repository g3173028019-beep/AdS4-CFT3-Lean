import AdS4CFT3.ThermalHairBaldBFZeroBalancedGaussEquation
import AdS4CFT3.ThermalHairSchwarzBFRealWeylMonotonicity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The actual unit-horizon BF scalar master for every λ>0, z≥0

The convergent, positive zero-balanced hypergeometric series is
transported by x=1-r⁻² to the physical exterior canonical KG system.
The actual radial derivative and momentum derivative are recovered
from its checked two jets and Gauss equation. In particular this is
not merely a formal near-horizon expansion.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

def coordinate (r : ℝ):=1-(r⁻¹)^2
def amplitude (z x : ℝ):=x^(z/2)
def raw (lam z x : ℝ):=wave (cpar z) (productPar lam z) x
def first (lam z x : ℝ):=waveD (cpar z) (productPar lam z) x
def second (lam z x : ℝ):=waveDD (cpar z) (productPar lam z) x
def fieldShape (lam z x : ℝ):=amplitude z x*raw lam z x
def momentumShape (lam z x : ℝ):=(1-x)*amplitude z x*(2*x*first lam z x+z*raw lam z x)

theorem coordinate_range {r : ℝ} (h : 1<r):0<coordinate r ∧ coordinate r<1:=by
  have p:0<r:=by linarith
  have q:=inv_pos.mpr p
  have l:=inv_lt_one_of_one_lt₀ h
  dsimp [coordinate];constructor <;> nlinarith

theorem coordinate_derivative {r : ℝ} (rp : 0<r):HasDerivAt coordinate (2/r^3) r:=by
  have J:=((hasDerivAt_id' r).fun_inv rp.ne').fun_pow 2
  apply ((hasDerivAt_const r (1:ℝ)).fun_sub J).congr_deriv
  have e:r*r⁻¹=1:=mul_inv_cancel₀ rp.ne'
  field_simp [rp.ne']
  linear_combination (norm:=ring) 2*e

theorem amplitude_derivative {z x : ℝ} (xp : 0<x):
    HasDerivAt (amplitude z) (z/(2*x)*amplitude z x) x:=by
  convert (Real.hasDerivAt_rpow_const (p:=z/2) (x:=x) (Or.inl xp.ne')) using 1
  · rfl
  · unfold amplitude
    rw [Real.rpow_sub xp]
    simp only [Real.rpow_one]
    ring

theorem physical_shape_jet {lam z x : ℝ} (lp : 0<lam) (zp : 0≤z) (xp : 0<x) (x1 : x<1):
    HasDerivAt (fieldShape lam z) (amplitude z x*(first lam z x+z/(2*x)*raw lam z x)) x:=by
  have p:=physical_params lp zp
  have j:=wave_first_jet p.1 p.2 (x:=x) (by simpa [abs_of_pos xp] using x1)
  apply ((amplitude_derivative xp).fun_mul j).congr_deriv
  dsimp [raw,first];ring

theorem push_shape_jet {lam z x : ℝ} (lp : 0<lam) (zp : 0≤z) (xp : 0<x) (x1 : x<1):
    HasDerivAt (momentumShape lam z) ((z^2/(2*x)+(lam+3/4)/2)*fieldShape lam z x) x:=by
  have P:=physical_params lp zp
  have hx:|x|<1:=by simpa [abs_of_pos xp] using x1
  have j:=wave_first_jet P.1 P.2 hx
  have k:=wave_second_jet P.1 P.2 hx
  have r:=hasDerivAt_id' x
  have e:=(((hasDerivAt_const x (1:ℝ)).fun_sub r).fun_mul (amplitude_derivative (z:=z) xp)).fun_mul
    ((((r.fun_mul k).const_mul 2)).fun_add (j.const_mul z))
  convert e using 1
  · funext t;dsimp [momentumShape,raw,first];ring
  · have E:=true_scalar_Gauss lp zp xp x1
    dsimp only [fieldShape,first,raw,second]
    linear_combination (norm:=field_simp [xp.ne'] <;> ring) -2*amplitude z x*E

def field (lam z r : ℝ):=fieldShape lam z (coordinate r)
def momentum (lam z r : ℝ):=momentumShape lam z (coordinate r)

theorem actual_scalar_mode {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    RealWeyl.Mode 1 lam z (field lam z) (momentum lam z):=by
  constructor
  · intro r h
    have p:0<r:=by linarith
    have x₀:=coordinate_range h
    have f:RealWeyl.f 1 r=r^2*coordinate r:=by
      dsimp [RealWeyl.f,coordinate];field_simp [p.ne'] <;> ring
    apply ((physical_shape_jet lp zp x₀.1 x₀.2).comp r (coordinate_derivative p)).congr_deriv
    dsimp [field,momentum,momentumShape,RealWeyl.kinetic]
    rw [f];field_simp [p.ne',x₀.1.ne']
    dsimp [coordinate];field_simp [p.ne'] <;> ring
  · intro r h
    have p:0<r:=by linarith
    have x₀:=coordinate_range h
    have f:RealWeyl.f 1 r=r^2*coordinate r:=by
      dsimp [RealWeyl.f,coordinate];field_simp [p.ne'] <;> ring
    apply ((push_shape_jet lp zp x₀.1 x₀.2).comp r (coordinate_derivative p)).congr_deriv
    dsimp [field,RealWeyl.potential,RealWeyl.angular]
    rw [f];field_simp [p.ne',x₀.1.ne'] <;> ring

#print axioms actual_scalar_mode
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
