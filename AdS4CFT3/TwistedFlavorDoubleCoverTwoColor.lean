import AdS4CFT3.TwistedFlavorDoubleCoverHandle
import AdS4CFT3.TwistedFlavorRankOneOriginalFibres
/-! # The actual first center-fixed sector: N=2,k=2
At reduced rank one the even determinant is exactly the level squared
but the odd channel is not. Its zeroes are explicit. We evaluate the
equal-fugacity physical genus-three competitor at the genuine ±1 holonomies. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical Matrix
open scoped Matrix
private def colorEquiv : Fin 2 ≃ Cartan 1:=(@finSumFinEquiv 1 1).symm
private theorem color_zero:colorEquiv 0=low 0:=by decide
private theorem color_one:colorEquiv 1=high 0:=by decide

theorem two_color_odd (k:ℕ)(Y:Four)(z:Point 1):
    (oddJac k Y z).det=(2*(k:ℂ))^2-4*plusScore Y z 0 0*minusScore Y z 0 0:=by
  rw [←Matrix.det_submatrix_equiv_self colorEquiv (oddJac k Y z),Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply,color_zero,color_one,oddJac,Matrix.sub_apply,sameSheet,otherSheet,
    low,high,Fin.sum_univ_one,ite_true,eq_self];ring

theorem two_color_exact (k:ℕ)(hk:0<k){Y:Four}{z:Point 1}{τ:ℂ}(nz:∀u,z u≠0)
    (R:regularFour (squareY Y) (squarePoint z))(sol:∀u,fourRows k τ (squareY Y) (squarePoint z) u=1):
    fourHandle (2*k) τ Y (liftPoint z)=fourHandle k τ (squareY Y) (squarePoint z)^2*
      (1-plusScore Y z 0 0*minusScore Y z 0 0/(k:ℂ)^2)^2:=by
  rw [original_handle_recursion nz R sol,two_color_odd,on_solution_jac sol,RelativeCartan.rank_one_level_squared]
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have simple (x y:ℂ):((2*(k:ℂ))^2-4*x*y)/((2:ℂ)^(2*1)*(k:ℂ)^2)=1-x*y/(k:ℂ)^2:=by
    norm_num
    field_simp [kn] <;>ring
  rw [simple]

def equalFlavors:Four:=fun _=>I
def unitSeed:Point 1:=fun _=>1
theorem actual_equal_two_color :
    (∀u,fourRows 2 1 equalFlavors (liftPoint unitSeed) u=1) ∧
    regularFour equalFlavors (liftPoint unitSeed) ∧
    (oddJac 1 equalFlavors unitSeed).det= -12 ∧
    fourHandle 2 1 equalFlavors (liftPoint unitSeed)=2304 ∧
    (∑i:Fin (1+1),liftPoint unitSeed (low i))=0 ∧
    (∑i:Fin (1+1),liftPoint unitSeed (high i))=0:=by
  have sq:squareY equalFlavors=fun _=>-1:=by funext i;exact Complex.I_sq
  have nz:∀u,unitSeed u≠0:=fun _=>one_ne_zero
  have R:regularFour (squareY equalFlavors) (squarePoint unitSeed):=by
    intro i j;rw [sq];norm_num [squarePoint,unitSeed,reg,numer,denom]
  have sol:∀u,fourRows 1 1 (squareY equalFlavors) (squarePoint unitSeed) u=1:=by
    intro u;cases u <;>rw [sq] <;>norm_num [fourRows,squarePoint,unitSeed,scattering,numer,denom]
  have P:plusScore equalFlavors unitSeed 0 0= -2*I:=by
    norm_num [plusScore,equalFlavors,unitSeed,score,logPrime]
    apply Complex.ext <;>norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have M:minusScore equalFlavors unitSeed 0 0=2*I:=by
    norm_num [minusScore,equalFlavors,unitSeed,score,logPrime]
    apply Complex.ext <;>norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have red:fourHandle 1 1 (squareY equalFlavors) (squarePoint unitSeed)= -16:=by
    rw [One.physical_residue sol,sq];norm_num [residue,squarePoint,unitSeed]
  have C:=two_color_exact 1 (by decide) nz R sol
  have pm:plusScore equalFlavors unitSeed 0 0*minusScore equalFlavors unitSeed 0 0=4:=by
    rw [P,M];linear_combination -4*Complex.I_sq
  rw [pm,red] at C;norm_num at C
  have t:=all_odd_windings_zero unitSeed (1:ℤ) (by decide)
  refine ⟨(original_cover_iff 1 1 equalFlavors unitSeed).mpr sol,(original_cover_regular _ _).mpr R,?_,?_,by simpa using t.1,by simpa using t.2⟩
  · rw [two_color_odd,mul_assoc,pm];norm_num
  · exact C

#print axioms two_color_exact
#print axioms actual_equal_two_color
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

