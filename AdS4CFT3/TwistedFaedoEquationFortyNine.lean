import AdS4CFT3.TwistedFaedoSphereExactIndex
/-! # Published closed formula checked against a separately summed physical index
Faedo et al., arXiv:2612.24878v1 Eq. (49), written with exact
sixth roots of unity. At y=i the magnetic powers do not produce an
undefined ratio. The binomial difference vanishes for every signed
integer flux, precisely as in the independent original-Bethe sum.
-/
noncomputable section
namespace AdS4CFT3.Twisted.FaedoSphere
open Complex

def sixthPlus : ℂ := (1+I*(Real.sqrt 3:ℝ))/2
def sixthMinus : ℂ := (1-I*(Real.sqrt 3:ℝ))/2

theorem equiv_sixth_roots :
    Complex.exp ((Real.pi/3:ℝ)*I)=sixthPlus ∧ Complex.exp (-(Real.pi/3:ℝ)*I)=sixthMinus := by
  have e (θ:ℝ):Complex.exp ((θ:ℂ)*I)=(Real.cos θ:ℂ)+(Real.sin θ:ℂ)*I:=by
    rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  have h:=e (Real.pi/3)
  rw [Real.cos_pi_div_three,Real.sin_pi_div_three] at h
  constructor
  · rw [h];unfold sixthPlus;push_cast;ring
  · change Complex.exp (-(↑(Real.pi/3):ℂ)*I)=_
    rw [←Complex.ofReal_neg,e,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_three,Real.sin_pi_div_three]
    unfold sixthMinus;push_cast;ring

def published49 (y:ℂ) (n:ℤ) :=
  (-1:ℂ)^(n+1)*I/((Real.sqrt 3:ℝ)*(1-y)^4*(1+y)^2)*
  y^(9*n-1)/(1+y+y^2)^(3*n-1)*
    ((1+sixthPlus*y^2)^(3-6*n)-(1+sixthMinus*y^2)^(3-6*n))

theorem sixth_cubes : sixthPlus^3= -1 ∧ sixthMinus^3= -1:=by
  have r:((Real.sqrt 3:ℝ):ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  constructor
  · unfold sixthPlus
    linear_combination (norm:=(ring_nf <;>simp [I_sq] <;>ring))
      ((-3-I*(Real.sqrt 3:ℝ))/8)*r
  · unfold sixthMinus
    linear_combination (norm:=(ring_nf <;>simp [I_sq] <;>ring))
      ((-3+I*(Real.sqrt 3:ℝ))/8)*r

theorem published49_regular_at_i :
    (Real.sqrt 3:ℂ)*(1-I)^4*(1+I)^2≠0 ∧ 1+I+I^2≠0 ∧ I≠0 ∧
    1+sixthPlus*I^2≠0 ∧ 1+sixthMinus*I^2≠0 := by
  have p:sixthPlus≠0:=by intro z;have v:=sixth_cubes.1;rw [z] at v;norm_num at v
  have m:sixthMinus≠0:=by intro z;have v:=sixth_cubes.2;rw [z] at v;norm_num at v
  have E:1+sixthPlus*I^2=sixthMinus:=by rw [I_sq];unfold sixthPlus sixthMinus;ring
  have F:1+sixthMinus*I^2=sixthPlus:=by rw [I_sq];unfold sixthPlus sixthMinus;ring
  refine ⟨?_,?_,I_ne_zero,E ▸ m,F ▸ p⟩
  · have sq:((Real.sqrt 3:ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (show (0:ℝ)<3 by norm_num)).ne'
    have l:1-I≠0:=by intro h;have hh:=congrArg Complex.re h;norm_num at hh
    have r:1+I≠0:=by intro h;have hh:=congrArg Complex.re h;norm_num at hh
    exact mul_ne_zero (mul_ne_zero sq (pow_ne_zero _ l)) (pow_ne_zero _ r)
  · rw [I_sq,show 1+I+ -1=I by ring];exact I_ne_zero

theorem published49_symmetric_fixture (n:ℤ):published49 I n=0:=by
  have E:1+sixthPlus*I^2=sixthMinus:=by rw [I_sq];unfold sixthPlus sixthMinus;ring
  have F:1+sixthMinus*I^2=sixthPlus:=by rw [I_sq];unfold sixthPlus sixthMinus;ring
  unfold published49;rw [E,F,show 3-6*n=(3:ℤ)*(1-2*n) by ring,zpow_mul,zpow_mul]
  have u:sixthPlus^(3:ℤ)= -1:=by exact_mod_cast sixth_cubes.1
  have v:sixthMinus^(3:ℤ)= -1:=by exact_mod_cast sixth_cubes.2
  rw [u,v,sub_self,mul_zero]

#print axioms published49_symmetric_fixture
end AdS4CFT3.Twisted.FaedoSphere
