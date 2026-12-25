import AdS4CFT3.HydroElectricRNDyonicChargeFourierWindow
import AdS4CFT3.HydroElectricRNDyonicDimensionfulChaosCircle
/-!
# An actual dimensional charge annulus for dyonic energy pole-skipping

Convert the uniform local charge band to magnetic induction, electric
density, horizon radius and Hawking temperature. For every h>0 the
electric/magnetic orientation is unrestricted and is calculated from
n,B themselves; the radial width is in the *dimensionless* charge
a=(n²+B²)/(4h⁴), not in fixed bulk field units. No lower bound for
its width is claimed.
-/
noncomputable section
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation Longitudinal.MagneticCrossing
open RN.Lab (chargeParameter angularCos angularSin hawking dimensionful dimensionless physicalStar scaling)

def normalizedCharge (a:ℝ):ℂ:=(a:ℂ)-a0
def measuredDyonic (h n b:ℝ):Param→Param:=
  energyMap 1 ((angularCos n b)^2) (normalizedCharge (chargeParameter h n b)) ∘ dimensionless h

theorem hawking_charge {h:ℝ} (hp:0<h) (n b:ℝ):
    4*Real.pi*hawking h n b=h*(3-chargeParameter h n b):=by
  unfold hawking chargeParameter;field_simp [Real.pi_ne_zero,hp.ne'] <;>ring

theorem chaos_physical {h:ℝ} (hp:0<h) (n b:ℝ):
    dimensionful h (critical (normalizedCharge (chargeParameter h n b)))=physicalStar h n b:=by
  have T:((4*Real.pi*hawking h n b:ℝ):ℂ)=(h:ℂ)*(3-(chargeParameter h n b:ℂ)):=by
    exact_mod_cast hawking_charge hp n b
  push_cast at T
  have norm:a0+normalizedCharge (chargeParameter h n b)=(chargeParameter h n b:ℂ):=by unfold normalizedCharge;ring
  apply Prod.ext
  · change (h:ℂ)^2*(-(3-(a0+normalizedCharge (chargeParameter h n b))))=((-4*Real.pi*hawking h n b*h:ℝ):ℂ)
    rw [norm];push_cast;linear_combination (norm:=ring) (h:ℂ)*T
  · change (h:ℂ)*((3-(a0+normalizedCharge (chargeParameter h n b)))/2)=((2*Real.pi*hawking h n b:ℝ):ℂ)
    rw [norm];push_cast;linear_combination (norm:=ring) -T/2

theorem physical_orientation {h n b:ℝ} (hp:0<h) (charged:0<chargeParameter h n b):
    0<n^2+b^2 ∧ (angularCos n b)^2+(angularSin n b)^2=1 ∧ (angularCos n b)^2∈Icc (0:ℝ) 1:=by
  have c:0<4*h^4:=by positivity
  have pos:0<n^2+b^2:=(div_pos_iff_of_pos_right c).mp charged
  have sq:Real.sqrt (n^2+b^2)≠0:=(Real.sqrt_pos.mpr pos).ne'
  have U:(angularCos n b)^2+(angularSin n b)^2=1:=by
    unfold angularCos angularSin;field_simp [sq];rw [Real.sq_sqrt pos.le]
  exact ⟨pos,U,sq_nonneg _,by linarith only [U,sq_nonneg (angularSin n b)]⟩


end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
