import AdS4CFT3.MellinBPSRadialGaussMass
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# Explicit integrated radial oscillator strengths of 3333 and 2345

These are zeroth moments of the true pole weights, not of a model
density chosen to match the predicted 11d flat tensor. The unequal
s-channel has a positive first coefficient but negative subsequent
ones, and a different exact total than the positive crossed tower.
-/
namespace AdS4CFT3.MellinBPSFlatMeasuredMasses
open Real
open MellinAllBPSExchangeSupport (pair Chan four_distinct)
open MellinAllBPSExchangeResidue (radial)
open MellinAllBPSPhysicalTower (centre shift)
open MellinBPSRadialGaussMass (parameters gauss original_mass ground)
open MellinAllBPSHighEnergyRay (mass)
noncomputable section

def three:MellinAllBPSExchangeSupport.Weights:=⟨3,3,3,3⟩
def mixed (x:Chan):=pair four_distinct x
def charge:Chan→ℕ | .s=>3|.t=>5|.u=>4

theorem gamma_values :
    gauss (-1/2) (1/2) 3=128/(45*π) ∧ gauss (1/2) (1/2) 4=256/(75*π) ∧
    gauss (1/2) (1/2) (7/2)=45*π/128 ∧ gauss 0 (1/2) (7/2)=1:=by
  have A:Gamma (3/2)=sqrt π/2:=by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq];ring
  have B:Gamma (5/2)=3*sqrt π/4:=by
    rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),A];ring
  have C:Gamma (7/2)=15*sqrt π/8:=by
    rw [show (7/2:ℝ)=5/2+1 by norm_num,Gamma_add_one (by norm_num),B];ring
  have I:Gamma 3=2:=by convert Gamma_nat_eq_factorial 2 using 1 <;> norm_num
  have J:Gamma 4=6:=by convert Gamma_nat_eq_factorial 3 using 1 <;> norm_num
  have D:sqrt π≠0:=(sqrt_pos.mpr pi_pos).ne'
  have E:sqrt π^2=π:=sq_sqrt pi_pos.le
  unfold gauss
  norm_num [A,B,C,I,J]
  rw [←E]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg π)]
  repeat' constructor
  all_goals first | exact D | (field_simp [D] <;> ring) | ring

def factor:Chan→ℝ | .s=>128/(45*π) | .t=>256/(75*π) | .u=>1

theorem true_mixed (x:Chan):mass (mixed x) (charge x)=radial (mixed x) (charge x) 0*factor x:=by
  have H:=gamma_values
  cases x
  · have P:parameters (mixed .s) (charge .s) (-1/2) (1/2):=by
      right;norm_num [mixed,charge,shift,pair,four_distinct]
    rw [original_mass (by decide) P (by norm_num),show centre (charge .s)=3 by norm_num [centre,charge],H.1]
    rfl
  · have P:parameters (mixed .t) (charge .t) (1/2) (1/2):=by
      left;norm_num [mixed,charge,shift,pair,four_distinct]
    rw [original_mass (by decide) P (by norm_num),show centre (charge .t)=4 by norm_num [centre,charge],H.2.1]
    rfl
  · have P:parameters (mixed .u) (charge .u) 0 (1/2):=by
      right;norm_num [mixed,charge,shift,pair,four_distinct]
    rw [original_mass (by decide) P (by norm_num),show centre (charge .u)=7/2 by norm_num [centre,charge],H.2.2.2]
    rfl

theorem true_three_massive :mass three 4=radial three 4 0*(45*π/128):=by
  have P:parameters three 4 (1/2) (1/2):=by left;norm_num [three,shift]
  rw [original_mass (by decide) P (by norm_num),show centre 4=7/2 by norm_num [centre],gamma_values.2.2.1]

theorem true_three_stress :mass three 2=radial three 2 0:=by
  unfold mass
  apply tsum_eq_single 0
  intro m hm
  rw [MellinAllBPSExchangeResidue.radial_iff (by decide)]
  left;norm_num [three,MellinAllBPSExchangeSupport.dead];omega

theorem signed_deficit : factor .s<1 ∧ 1<factor .t:=by
  unfold factor
  constructor
  · rw [div_lt_one (by positivity)];linarith [Real.pi_gt_three]
  · rw [one_lt_div (by positivity)];linarith [Real.pi_lt_d2]

#print axioms true_mixed
#print axioms true_three_massive
end
end AdS4CFT3.MellinBPSFlatMeasuredMasses
