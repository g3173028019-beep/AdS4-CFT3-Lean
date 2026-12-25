import AdS4CFT3.HopfSpinCover
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Spin connection in the extrinsic ambient trivialization of the round
sphere. The intrinsic Clifford generator uses the outward normal. The
coefficient of the geometric connection is fixed by the Clifford Leibniz
rule for the projected Levi-Civita connection; the sign is a convention. -/
noncomputable section
namespace AdS4CFT3.SphereSpinConnection
open HopfClifford
abbrev Vec := Axis → ℝ

def dot (x y : Vec) : ℝ := ∑ i, x i*y i
def slash (x : Vec) : EndSpin := ∑ i, (x i:ℂ) • gamma i

theorem slash_add (x y : Vec) : slash (x+y)=slash x+slash y := by
  simp only [slash,Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

theorem slash_smul (r : ℝ) (x : Vec) : slash (r • x)=(r:ℂ) • slash x := by
  simp [slash,Finset.smul_sum,smul_smul,smul_eq_mul]

private theorem slash_product (x y : Vec) : slash x*slash y =
    ∑ i, ∑ j, ((x i:ℂ)*(y j:ℂ)) • (gamma i*gamma j) := by
  unfold slash;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum];simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (y _:ℂ) (x i:ℂ)]

private theorem gamma_rel (i j : Axis) : gamma i*gamma j+gamma j*gamma i=(if i=j then (2:ℂ) else 0) • (1 : EndSpin) :=
  clifford_relations i j

theorem slash_anticommutator (x y : Vec) :
    slash x*slash y+slash y*slash x = (2*(dot x y:ℂ)) • (1 : EndSpin) := by
  rw [slash_product,slash_product]
  conv_lhs => rhs;rw [Finset.sum_comm]
  simp_rw [←Finset.sum_add_distrib]
  have hi (i : Axis) : (∑ j, (((x i:ℂ)*(y j:ℂ)) • (gamma i*gamma j) +
      ((y j:ℂ)*(x i:ℂ)) • (gamma j*gamma i))) = (2*((x i:ℂ)*(y i:ℂ))) • (1:EndSpin) := by
    simp_rw [mul_comm (y _:ℂ) (x i:ℂ), ←smul_add, gamma_rel]
    rw [Finset.sum_eq_single i]
    · simp [smul_smul,mul_comm]
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  simp_rw [hi]
  rw [←Finset.sum_smul];congr 1;simp [dot,Finset.mul_sum]

theorem slash_square (x : Vec) : slash x*slash x = (dot x x:ℂ) • (1 : EndSpin) := by
  have hh := congrArg (fun T : EndSpin => (1/2:ℂ) • T) (slash_anticommutator x x)
  change (1/2:ℂ) • (slash x*slash x+slash x*slash x) = (1/2:ℂ) • ((2*(dot x x:ℂ)) • (1:EndSpin)) at hh
  rw [←two_smul ℂ _,smul_smul,smul_smul,←mul_assoc] at hh
  rw [show (1/2:ℂ)*2=1 by norm_num,one_smul,one_mul] at hh;exact hh

theorem slash_normal_anti (n x : Vec) (ht : dot n x=0) :
    slash n*slash x = -(slash x*slash n) := by
  have h := slash_anticommutator n x;rw [ht] at h
  exact eq_neg_of_add_eq_zero_left (by simpa using h)

/-- Intrinsic Riemannian Clifford convention c(X)^2=-g(X,X). -/
def intrinsic (n x : Vec) : EndSpin := slash n*slash x

theorem intrinsic_product (n x y : Vec) (hn : dot n n=1) (hx : dot n x=0) :
    intrinsic n x*intrinsic n y = -(slash x*slash y) := by
  have hs : slash n*slash n=1 := by rw [slash_square,hn];simp
  unfold intrinsic
  calc (slash n*slash x)*(slash n*slash y) = (-(slash x*slash n))*(slash n*slash y) := by rw [slash_normal_anti n x hx]
       _ = -((slash x*slash n)*(slash n*slash y)) := by rfl
       _ = -(slash x*((slash n*slash n)*slash y)) := by simp only [mul_assoc]
       _ = _ := by rw [hs,one_mul]

theorem intrinsic_anticommutator (n x y : Vec) (hn : dot n n=1) (hx : dot n x=0) (hy : dot n y=0) :
    intrinsic n x*intrinsic n y+intrinsic n y*intrinsic n x = (-(2*(dot x y:ℂ))) • (1:EndSpin) := by
  rw [intrinsic_product n x y hn hx,intrinsic_product n y x hn hy,←neg_add,slash_anticommutator]
  exact (neg_smul (2*(dot x y:ℂ)) (1:EndSpin)).symm

/-- Shape operator coefficient in the spinorial Gauss formula. R is the
sphere radius and n its *unit* outward normal. -/
def connectionTerm (R : ℝ) (n x : Vec) : EndSpin := ((2*(R:ℂ))⁻¹) • intrinsic n x

/-- Actual Levi-Civita derivative of a tangent field along a sphere curve:
normal derivative n'=x/R and differentiating n·Y=0 gives the normal
component of Y'. This formula removes precisely that component. -/
def projectedDerivative (R : ℝ) (n x y yd : Vec) : Vec := yd+(dot x y/R) • n

/-- Compatibility of the spin connection with the *geometric* projected
tangent connection; no Killing equation or spectrum is used here. -/
theorem spin_Leibniz (R : ℝ) (hR : R≠0) (n x y yd : Vec)
    (hn : dot n n=1) (hx : dot n x=0) (hy : dot n y=0) :
    slash (R⁻¹ • x)*slash y + slash n*slash yd +
      connectionTerm R n x*intrinsic n y - intrinsic n y*connectionTerm R n x =
        intrinsic n (projectedDerivative R n x y yd) := by
  have hs : slash n*slash n=1 := by rw [slash_square,hn];simp
  unfold connectionTerm
  rw [smul_mul_assoc,mul_smul_comm,intrinsic_product n x y hn hx,intrinsic_product n y x hn hy,
    slash_smul,smul_mul_assoc]
  simp only [projectedDerivative,intrinsic,slash_add,slash_smul,mul_add,mul_smul_comm,hs,
    Complex.ofReal_inv,Complex.ofReal_div]
  have h2 : (R:ℂ)⁻¹=(2:ℂ)*(2*(R:ℂ))⁻¹ := by
    field_simp [show (R:ℂ)≠0 by exact_mod_cast hR]
  have hf : ((2*(R:ℂ))⁻¹*(2*(dot x y:ℂ)))=(dot x y:ℂ)/(R:ℂ) := by
    field_simp [show (R:ℂ)≠0 by exact_mod_cast hR]
  have hcomb := congrArg (fun A : EndSpin => (2*(R:ℂ))⁻¹ • A) (slash_anticommutator x y)
  simp only [smul_add,smul_smul,hf] at hcomb
  rw [←hcomb,h2,mul_smul,smul_neg,smul_neg,two_smul]
  abel

end AdS4CFT3.SphereSpinConnection
#print axioms AdS4CFT3.SphereSpinConnection.spin_Leibniz
