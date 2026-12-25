import AdS4CFT3.TwistedFaedoPhysicalSphereZero
import Mathlib.Analysis.Calculus.Deriv.ZPow
/-! # Multiplicity of the physical cancellation
The two sector amplitudes do not touch tangentially at y=i: their
difference crosses with nonzero complex derivative for *every* integer
magnetic flux. The other factors in published equation (49) are regular
and nonzero there.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex Real

def sphereDifference (n:ℤ) (y:ℂ):=(1+sixthPlus*y^2)^(3-6*n)-(1+sixthMinus*y^2)^(3-6*n)

theorem primitive_pair_units : sixthPlus*sixthMinus=1 ∧ sixthPlus-sixthMinus=I*(Real.sqrt 3:ℝ) ∧
    sixthPlus+sixthMinus=1:=by
  have r:((Real.sqrt 3:ℝ):ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  unfold sixthPlus sixthMinus;refine ⟨?_,by ring,by ring⟩
  linear_combination (norm:=(ring_nf <;>simp [I_sq] <;>ring)) (1/4:ℂ)*r

theorem sphere_difference_derivative (n:ℤ):
    let m:ℤ:=3-6*n
    HasDerivAt (sphereDifference n) (((m:ℂ)*2)*(Real.sqrt 3:ℝ)) I := by
  let m:ℤ:=3-6*n
  let P:=sixthPlus;let M:=sixthMinus
  obtain ⟨unit,diff,sum⟩:=primitive_pair_units
  have pn:=mul_ne_zero_iff.mp (show P*M≠0 by rw [show P*M=1 from unit];norm_num)
  have e:1+P*I^2=M:=by rw [I_sq];linear_combination -sum
  have f:1+M*I^2=P:=by rw [I_sq];linear_combination -sum
  have powers(a:ℂ)(cube:a^3= -1):a^m= -1:=by
    have m0:m=(3:ℤ)*(1-2*n):=by dsimp [m];ring
    rw [m0,zpow_mul,show a^(3:ℤ)= -1 by exact_mod_cast cube]
    rw [show 1-2*n=1+2*(-n) by ring,zpow_add₀ (by norm_num),zpow_mul];norm_num
  have mp:M^(m-1)= -P:=by rw [zpow_sub_one₀ pn.2,powers M sixth_cubes.2];rw [show M⁻¹=P from (eq_inv_of_mul_eq_one_left unit).symm];ring
  have pp:P^(m-1)= -M:=by rw [zpow_sub_one₀ pn.1,powers P sixth_cubes.1];rw [show P⁻¹=M from (eq_inv_of_mul_eq_one_left (mul_comm M P ▸ unit)).symm];ring
  have g(c:ℂ)(nz:1+c*I^2≠0):
      HasDerivAt (fun y:ℂ=>(1+c*y^2)^m) ((m:ℂ)*(1+c*I^2)^(m-1)*(c*(2*I))) I:=by
    have dr:HasDerivAt (fun y:ℂ=>y^2) (2*I) I:=by simpa using hasDerivAt_pow 2 I
    exact (hasDerivAt_zpow m _ (Or.inl nz)).comp I ((dr.const_mul c).const_add 1)
  have A:=g P (e ▸ pn.2);have B:=g M (f ▸ pn.1)
  apply (A.sub B).congr_deriv
  rw [e,f,mp,pp]
  change (m:ℂ)* -P*(P*(2*I))-(m:ℂ)* -M*(M*(2*I))=(m:ℂ)*2*(Real.sqrt 3:ℝ)
  calc _= -(m:ℂ)*2*I*((P-M)*(P+M)):=by ring
       _=_:=by rw [show P-M=_ from diff,show P+M=_ from sum];ring_nf;rw [I_sq];ring

#print axioms sphere_difference_derivative
end AdS4CFT3.Twisted.FaedoSphere
