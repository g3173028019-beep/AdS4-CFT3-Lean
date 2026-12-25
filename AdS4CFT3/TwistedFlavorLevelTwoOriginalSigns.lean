import AdS4CFT3.TwistedFlavorLevelTwoSignSectors
import AdS4CFT3.TwistedFlavorDoubleCoverEqualIndex
import AdS4CFT3.TwistedFaedoArchiveNormalization
/-! # Extracting the physical half-row signs from each actual Weyl vacuum
No branch of the complex logarithm is chosen: all four signs are
rational functions of the holonomies. Weyl permutations reorder them.
The product constraint follows by cancellation of exactly the same four
edges, not by excluding a shared center by hand. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Abelian Physical DoubleCover
open AdS4CFT3.Twisted.FaedoSphere

def halfEdge (a b:ℂ):ℂ:=(a-I*b)/(a+I*b)
def lowerSign (a b B:ℂ):ℂ:=a*halfEdge a b*halfEdge a B
def upperSign (a A b:ℂ):ℂ:=b*halfEdge a b*halfEdge A b

theorem edge_domain {a b:ℂ}(an:a≠0)(reg':reg equalFlavors (b/a)):
    a-I*b≠0 ∧ a+I*b≠0 ∧ a^2+b^2≠0:=by
  have p:1-I*(b/a)≠0:=left_ne_zero_of_mul reg'.1
  have m:I-b/a≠0:=left_ne_zero_of_mul reg'.2
  have f:1-I*(b/a)=(a-I*b)/a:=by field_simp [an]
  have g:I-b/a=I*(a+I*b)/a:=by field_simp [an];linear_combination -b*I_sq
  have pn:a-I*b≠0:=by intro e;rw [f,e,zero_div] at p;exact p rfl
  have mn:a+I*b≠0:=by intro e;rw [g,e,mul_zero,zero_div] at m;exact m rfl
  refine ⟨pn,mn,?_⟩
  have fact:a^2+b^2=(a-I*b)*(a+I*b):=by linear_combination b^2*I_sq
  rw [fact];exact mul_ne_zero pn mn

theorem lower_half_row (a b B:ℂ)(p:a+I*b≠0)(q:a+I*B≠0):
    Row I (lowerSign a b B) a (b*B) (b+B):=by
  let l:=lowerSign a b B
  have e:l*((a+I*b)*(a+I*B))=a*((a-I*b)*(a-I*B)):=by
    dsimp [l,lowerSign,halfEdge];field_simp [p,q]
  have d:(a+I*b)*(a+I*B)=a^2+I*(b+B)*a-b*B:=by linear_combination b*B*I_sq
  have n:(a-I*b)*(a-I*B)=a^2-I*(b+B)*a-b*B:=by linear_combination b*B*I_sq
  rw [d,n] at e;change (a-l)*(a^2-b*B)=_;linear_combination -e

private theorem two_half_cross (a p q r s:ℂ)(pn:p≠0)(qn:q≠0):
    (a*(r/p)*(s/q))*(p*q)=a*(r*s):=by field_simp [pn,qn]

theorem upper_half_row (a A b:ℂ)(p:a+I*b≠0)(q:A+I*b≠0):
    Row (-I) (upperSign a A b) b (a*A) (a+A):=by
  let u:=upperSign a A b
  have e:u*((a+I*b)*(A+I*b))=b*((a-I*b)*(A-I*b)):=by
    exact two_half_cross _ _ _ _ _ p q
  have d:(a+I*b)*(A+I*b)=a*A+I*(a+A)*b-b^2:=by linear_combination b^2*I_sq
  have n:(a-I*b)*(A-I*b)=a*A-I*(a+A)*b-b^2:=by linear_combination b^2*I_sq
  rw [d,n] at e;change (b-u)*(b^2-a*A)=_;linear_combination e

theorem physical_squared_rows (z:Point 2)(nz:∀u,z u≠0)(R:regularFour equalFlavors z):
    (∀i:Fin 2,fourRows 2 1 equalFlavors z (low i)=(lowerSign (z (low i)) (z (high 0)) (z (high 1)))^2) ∧
    (∀j:Fin 2,fourRows 2 1 equalFlavors z (high j)=(upperSign (z (low 0)) (z (low 1)) (z (high j)))^2):=by
  have f(i j:Fin 2):scattering equalFlavors (z (high j)/z (low i))=halfEdge (z (low i)) (z (high j))^2:=
    (match_scattering (nz _) (edge_domain (nz _) (R i j)).1 (edge_domain (nz _) (R i j)).2.1).1
  constructor
  · intro i;change _^2*(∏j,scattering _ _)=_;simp only [Fin.prod_univ_two,f,lowerSign,mul_pow];ring
  · intro j;change 1*(_^2*(∏i,scattering _ _))=_;simp only [Fin.prod_univ_two,f,upperSign,mul_pow,one_mul];ring

theorem original_root_sign_data {z:Point 2}(sol:∀u,fourRows 2 1 equalFlavors z u=1)(active:fourHandle 2 1 equalFlavors z≠0):
    let a:=z (low 0);let A:=z (low 1);let b:=z (high 0);let B:=z (high 1)
    Signs a A b B (lowerSign a b B) (lowerSign A b B) (upperSign a A b) (upperSign a A B):=by
  intro a A b B
  have dom:=true_domain (by decide:0<2) (phase_nz equal_phase) sol active
  have e(i j:Fin 2):=edge_domain (dom.1 (low i)) (dom.2.1 i j)
  have rr:=physical_squared_rows z dom.1 dom.2.1
  exact ⟨dom.1 _,dom.1 _,dom.1 _,dom.1 _,fun h=>Fin.zero_ne_one (dom.2.2.1.1 h),fun h=>Fin.zero_ne_one (dom.2.2.1.2 h),
    (e 0 0).2.2,(rr.1 0).symm.trans (sol _),(rr.1 1).symm.trans (sol _),(rr.2 0).symm.trans (sol _),(rr.2 1).symm.trans (sol _),
    lower_half_row _ _ _ (e 0 0).2.1 (e 0 1).2.1,lower_half_row _ _ _ (e 1 0).2.1 (e 1 1).2.1,
    upper_half_row _ _ _ (e 0 0).2.1 (e 1 0).2.1,upper_half_row _ _ _ (e 0 1).2.1 (e 1 1).2.1,
    by unfold lowerSign upperSign;ring⟩

#print axioms original_root_sign_data
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
