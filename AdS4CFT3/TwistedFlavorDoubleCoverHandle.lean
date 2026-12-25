import AdS4CFT3.TwistedFlavorDoubleCoverParity
import AdS4CFT3.TwistedFlavorDoubleCoverMeasure
/-! # The exact original handle of the rank-doubled, center-fixed vacuum
No large-rank hypothesis enters the formula. The reduced and covering
relative topological fugacities are equal. A degenerating odd eigenmode
can kill the covering handle; that possibility is not divided away.
All constants, including the doubled Cartan determinant and off-diagonal
Weyl measure between opposite sheets, are retained. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical Matrix
open scoped Matrix
theorem on_solution_jac {m k:ℕ}{Y:Four}{z:Point m}{τ:ℂ}(sol:∀u,fourRows k τ Y z u=1):
    ordinaryFour k τ Y z=jMatrix (k:ℂ) (pairScore Y z):=by
  have a:fourRows k τ Y z=fun _=>1:=funext sol
  unfold ordinaryFour;rw [a];simp

theorem original_ordinary_factor {m k:ℕ}{Y:Four}{z:Point m}{τ:ℂ}
    (R:regularFour (squareY Y) (squarePoint z))(sol:∀u,fourRows k τ (squareY Y) (squarePoint z) u=1):
    (ordinaryFour (2*k) τ Y (liftPoint z)).det=
    ((2:ℂ)^(2*m)*(ordinaryFour k τ (squareY Y) (squarePoint z)).det)*(oddJac k Y z).det:=by
  rw [on_solution_jac ((original_cover_iff k τ Y z).mpr sol),on_solution_jac sol]
  push_cast;exact genuine_log_jacobian_factor k R

private theorem scalar_factor (b a o d w s:ℂ)(sb:s^2=1)(bn:b≠0):
    (b*a*o)^2*w^2/(b^2*d^2)^2=(s*a^2*w/d^2)^2*(o/(b*a))^2:=by
  by_cases az:a=0
  · simp [az]
  by_cases dz:d=0
  · simp [dz]
  simp only [div_pow,mul_pow,sb,one_mul]
  field_simp [az,bn,dz] <;>ring

/-- Original level and reduced level differ by 2. The even matrix in
the denominator is the even *covering* block, i.e. 2 times the reduced
ordinary Jacobian on solutions. -/
theorem original_handle_recursion {m k:ℕ}{Y:Four}{z:Point m}{τ:ℂ}
    (nz:∀u,z u≠0)(R:regularFour (squareY Y) (squarePoint z))(sol:∀u,fourRows k τ (squareY Y) (squarePoint z) u=1):
    fourHandle (2*k) τ Y (liftPoint z)=fourHandle k τ (squareY Y) (squarePoint z)^2*
      ((oddJac k Y z).det/((2:ℂ)^(2*m)*(ordinaryFour k τ (squareY Y) (squarePoint z)).det))^2:=by
  have sign:((-1:ℂ)^(m^2))^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have dbl:(-1:ℂ)^((m+m)^2)=1:=by
    rw [show (m+m)^2=2*(2*m^2) by ring,pow_mul];norm_num
  have measure:(2:ℂ)^(4*m)=((2:ℂ)^(2*m))^2:=by rw [←pow_mul];congr 1;ring
  unfold fourHandle;rw [dbl,one_mul,original_ordinary_factor R sol,actual_matter_measure,full_denominator z nz,measure]
  exact scalar_factor _ _ _ _ _ _ sign (pow_ne_zero _ (by norm_num))

theorem original_cover_active_iff {m k:ℕ}{Y:Four}{z:Point m}{τ:ℂ}
    (nz:∀u,z u≠0)(R:regularFour (squareY Y) (squarePoint z))(sol:∀u,fourRows k τ (squareY Y) (squarePoint z) u=1)
    (active:fourHandle k τ (squareY Y) (squarePoint z)≠0):
    fourHandle (2*k) τ Y (liftPoint z)≠0 ↔ (oddJac k Y z).det≠0:=by
  have d:(ordinaryFour k τ (squareY Y) (squarePoint z)).det≠0:=by
    intro e;apply active;simp [fourHandle,e]
  rw [original_handle_recursion nz R sol]
  simp [active,d]

theorem all_odd_windings_zero {m:ℕ}(z:Point m)(d:ℤ)(odd:Odd d):
    (∑i:Fin (m+m),(liftPoint z (low i))^d)=0 ∧
    (∑i:Fin (m+m),(liftPoint z (high i))^d)=0:=by
  have opp(w:ℂ):(-w)^d= -(w^d):=by rw [←neg_one_mul w,mul_zpow,odd.neg_one_zpow,neg_one_mul]
  constructor <;>rw [Fin.sum_univ_add] <;>simp only [lift_plus_low,lift_minus_low,lift_plus_high,
    lift_minus_high,opp,Finset.sum_neg_distrib,add_neg_cancel]

theorem physical_log_recursion {m k:ℕ}{Y:Four}{z:Point m}{τ:ℂ}
    (nz:∀u,z u≠0)(R:regularFour (squareY Y) (squarePoint z))(sol:∀u,fourRows k τ (squareY Y) (squarePoint z) u=1)
    (active:fourHandle k τ (squareY Y) (squarePoint z)≠0)(odd:(oddJac k Y z).det≠0):
    Real.log ‖fourHandle (2*k) τ Y (liftPoint z)‖=
       2*Real.log ‖fourHandle k τ (squareY Y) (squarePoint z)‖+
       2*Real.log ‖(oddJac k Y z).det/((2:ℂ)^(2*m)*(ordinaryFour k τ (squareY Y) (squarePoint z)).det)‖:=by
  have d:(ordinaryFour k τ (squareY Y) (squarePoint z)).det≠0:=by intro e;apply active;simp [fourHandle,e]
  have q:(oddJac k Y z).det/((2:ℂ)^(2*m)*(ordinaryFour k τ (squareY Y) (squarePoint z)).det)≠0:=
    div_ne_zero odd (mul_ne_zero (pow_ne_zero _ (by norm_num)) d)
  rw [original_handle_recursion nz R sol,norm_mul,norm_pow,norm_pow,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr active))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr q)),Real.log_pow,Real.log_pow];norm_num

#print axioms original_handle_recursion
#print axioms original_cover_active_iff
#print axioms physical_log_recursion
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

