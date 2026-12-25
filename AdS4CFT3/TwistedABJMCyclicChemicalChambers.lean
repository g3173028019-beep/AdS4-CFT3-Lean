import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
/-! # Which positive chemical-potential lift survives any cyclic cover?
Write the original four positive angles as θ_a=Δ_a/(2π), with sum
one. Away from points where d θ_a is an integer the residues all lie
strictly between zero and one, but their sum can be one, two or three.
The physical principal 2π chamber survives exactly when Σ⌊d θ_a⌋=d−1.
Even the sign of the four half-fugacity product is kept explicitly. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Real Complex
abbrev ChemicalPoint:=Fin 4→ℝ

def residueAngles (d:ℕ)(θ:ChemicalPoint):ChemicalPoint:=fun a=>Int.fract ((d:ℝ)*θ a)
def turnLoss (d:ℕ)(θ:ChemicalPoint):ℤ:=∑a:Fin 4,⌊(d:ℝ)*θ a⌋
def winding (d:ℕ)(θ:ChemicalPoint):ℤ:=(d:ℤ)-turnLoss d θ
def regularCuts (d:ℕ)(θ:ChemicalPoint):Prop:=∀a,(d:ℝ)*θ a≠⌊(d:ℝ)*θ a⌋
def unitChamber (θ:ChemicalPoint):Prop:=(∀a,0<θ a∧θ a<1)∧∑a,θ a=1

theorem exact_angle_sum (d:ℕ)(θ:ChemicalPoint)(h:∑a,θ a=1):∑a,residueAngles d θ a=(winding d θ:ℝ):=by
  simp only [residueAngles,Int.fract,Finset.sum_sub_distrib,←Finset.mul_sum,h,mul_one,winding,turnLoss,
    Int.cast_sub,Int.cast_natCast,Int.cast_sum]

theorem pointwise_true_principal (d:ℕ)(θ:ChemicalPoint)(h:regularCuts d θ)(a:Fin 4):
    0<residueAngles d θ a∧residueAngles d θ a<1:=⟨Int.fract_pos.mpr (h a),Int.fract_lt_one _⟩

theorem three_windings_only (d:ℕ)(θ:ChemicalPoint)(sum:∑a,θ a=1)(smooth:regularCuts d θ):
    winding d θ=1∨winding d θ=2∨winding d θ=3:=by
  have pos:0<∑a,residueAngles d θ a:=Finset.sum_pos (fun a _=>(pointwise_true_principal d θ smooth a).1) univ_nonempty
  have top:(∑a,residueAngles d θ a)<4:=by
    have h:=Finset.sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun (a:Fin 4) _=>(pointwise_true_principal d θ smooth a).2)
    simpa using h
  rw [exact_angle_sum d θ sum] at pos top
  have lo:(0:ℤ)<winding d θ:=by exact_mod_cast pos
  have hi:winding d θ<(4:ℤ):=by exact_mod_cast top
  omega

theorem physical_lift_criterion (d:ℕ)(θ:ChemicalPoint)(sum:∑a,θ a=1)(smooth:regularCuts d θ):
    unitChamber (residueAngles d θ)↔turnLoss d θ=(d:ℤ)-1:=by
  have c:(∀a,0<residueAngles d θ a∧residueAngles d θ a<1):=pointwise_true_principal _ _ smooth
  rw [unitChamber,and_iff_right c,exact_angle_sum d θ sum]
  constructor
  · intro e;have h:winding d θ=1:=by exact_mod_cast e
    unfold winding at h;omega
  · intro h;rw [winding,h];push_cast;ring

def chemicalPhase (t:ℝ):ℂ:=Complex.exp (2*(π:ℂ)*Complex.I*(t:ℂ))
def chemicalHalf (t:ℝ):ℂ:=Complex.exp ((π:ℂ)*Complex.I*(t:ℂ))

theorem faithful_phase_power (d:ℕ)(θ:ChemicalPoint)(a:Fin 4):
    chemicalPhase (residueAngles d θ a)=chemicalPhase (θ a)^d:=by
  let z:ℤ:=⌊(d:ℝ)*θ a⌋
  have eq:(residueAngles d θ a:ℂ)=(d:ℂ)*(θ a:ℂ)-(z:ℂ):=by simp only [residueAngles,Int.fract,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast,z]
  unfold chemicalPhase
  rw [eq,show 2*(π:ℂ)*I*((d:ℂ)*(θ a:ℂ)-(z:ℂ))=
    (d:ℂ)*(2*(π:ℂ)*I*(θ a:ℂ))-(z:ℂ)*(2*(π:ℂ)*I) by ring,
    Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one,Complex.exp_natCast_mul]

theorem exact_half_fugacity_sign (d:ℕ)(θ:ChemicalPoint)(h:∑a,θ a=1):
    (∏a:Fin 4,chemicalHalf (residueAngles d θ a))=(-1:ℂ)^(winding d θ):=by
  unfold chemicalHalf
  rw [←Complex.exp_sum,←mul_sum,←Complex.ofReal_sum,exact_angle_sum d θ h]
  push_cast
  rw [mul_comm ((π:ℂ)*I),Complex.exp_intCast_mul,Complex.exp_pi_mul_I]

theorem equal_fraction_example:
    winding 2 (fun _=>1/4)=2 ∧ winding 3 (fun _=>1/4)=3 ∧ winding 5 (fun _=>1/4)=1:=by
  norm_num [winding,turnLoss,Fin.sum_univ_four]

#print axioms three_windings_only
#print axioms physical_lift_criterion
#print axioms exact_half_fugacity_sign
end AdS4CFT3.Twisted.CyclicSector
