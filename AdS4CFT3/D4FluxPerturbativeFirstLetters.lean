import AdS4CFT3.D4FluxPerturbativeColorPolynomials
import AdS4CFT3.D4FluxIndexWeylRelabel

/-! # First coefficients of the two oriented matter determinants

At D=2 the local derivative index has one value. The two fermions
start at grade three, while the scalar along each color edge has
both SU(2) weights at grade one. Expanding the *actual* finite
Bose/Pauli factor gives (r+r⁻¹)Tr(U_R)conj Tr(U_L) and its reversed
counterpart with s. This retains angular variables, so it can be
multiplied by the other matter orientation before Gauss projection. -/
noncomputable section
namespace AdS4CFT3.D4FluxPerturbativeFirstLetters
open MeasureTheory
open D4FluxPerturbativeColorPolynomials (Matter half oneLine line_const)
open D4FluxNonabelianOrdinaryIndexShell (entry cost maxOcc letter)
open D4FluxAbelianAllOrderFock (Local includeAtom deg charge1 cap fermion flav)
open D4FluxIndexHaarProjection (character edge Holonomy)
open D4FluxAnyRankResidualWeylIntegral (Color)
open D4FluxUnitaryMesonColorTrace (forward backward)
theorem singleton_zero:(1:Polynomial ℂ).coeff 1=0:=by rw [Polynomial.coeff_one];norm_num
theorem linear_product (U V:Polynomial ℂ):
    (U*V).coeff 1=U.coeff 1*V.coeff 0+U.coeff 0*V.coeff 1 := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>U.coeff i*V.coeff j)];norm_num [Finset.sum_range_succ];ring
theorem normalized {I:Type*} (S:Finset I) (P:I→Polynomial ℂ) (H:∀i,(P i).coeff 0=1):
    (∏i∈S,P i).coeff 0=1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_prod];apply Finset.prod_eq_one;intro i _
  rw [←Polynomial.coeff_zero_eq_eval_zero,H]
theorem first {I:Type*} (S:Finset I) (P:I→Polynomial ℂ) (H:∀i,(P i).coeff 0=1):
    (∏i∈S,P i).coeff 1=∑i∈S,(P i).coeff 1 := by
  classical
  induction S using Finset.induction with
  | empty=>simp only [Finset.prod_empty,Finset.sum_empty,singleton_zero]
  | insert i s notin ih=>rw [Finset.prod_insert notin,Finset.sum_insert notin,linear_product,normalized s P H,H,ih,mul_one,one_mul]
theorem shell {n:ℕ} (i j:Fin n) (o f b:Bool) (u:Fin (2/4+1)) (r s:ℂ) (x:Holonomy (Color n)):
    (oneLine (d:=2) r s x (i,j,o,f,b,u)).coeff 1=
      if f then 0 else (if b then (if o then r else s) else (if o then r else s)⁻¹)*
        character (edge (true,j) (false,i) (if o then 1 else -1)) x := by
  have e:u=0:=Fin.ext (by have I:=u.isLt;norm_num at I;omega);subst u
  rw [oneLine,D4FluxIndexWeylRelabel.factor,D4FluxIndexWeylRelabel.ordinaryFactor,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  cases o <;>cases f <;>cases b <;>
    norm_num [D4FluxIndexWeylRelabel.ordinaryFactor,maxOcc,cost,cap,deg,fermion,flav,includeAtom,charge1,
      D4FluxAbelianIndexOneLoop.kind,letter,D4FluxNonabelianOrdinaryIndexShell.gauge,Finset.sum_range_succ,
      Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_X_pow]
theorem character_of_half (n:ℕ) (o:Bool) (r s:ℂ) (x:Holonomy (Color n)):
    (half 2 o r s x).coeff 1=
      if o then (r+r⁻¹)*forward x else (s+s⁻¹)*backward x := by
  classical
  let P:=fun a:Matter n 2=>if a.2.2.1=o then oneLine r s x a else 1
  have C (a:Matter n 2):(P a).coeff 0=1:=by unfold P;split_ifs;exact line_const _ _ _ _;simp
  change (∏a:Matter n 2,P a).coeff 1=_
  rw [first _ P C];simp only [P,Fintype.sum_prod_type]
  cases o <;>simp only [ite_true,ite_false,Bool.false_eq_true,forward,backward,Finset.mul_sum]
  all_goals
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
    simp [Fintype.sum_bool,Fin.sum_univ_one,shell,singleton_zero,Polynomial.coeff_one];ring
end AdS4CFT3.D4FluxPerturbativeFirstLetters
#print axioms AdS4CFT3.D4FluxPerturbativeFirstLetters.character_of_half
