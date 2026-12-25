import AdS4CFT3.TwistedABJMOddChainPhysicalLinks
/-! # Exact finite row products of the desingularized boundary table
The adjacent chain rows have only the two possible links; every
non-adjacent pair and every spectator pair contributes one. These
finite product identities retain all original row factors at both
ends of the chain and include the last, detached upper color. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

def aTerm(i j:Fin (m+1))(v:Normals m):ℂ:=
  if h:j.val<m then if i.val=j.val then D.edgeAValue ⟨j.val,h⟩ v else 1 else 1
def bTerm(i j:Fin (m+1))(v:Normals m):ℂ:=
  if h:j.val<m then if i.val=j.val+1 then D.edgeBValue ⟨j.val,h⟩ v else 1 else 1

theorem boundaryLink_two_terms(i j:Fin (m+1))(v:Normals m):
    D.boundaryLink i j v=D.aTerm i j v*D.bTerm i j v:=by
  unfold boundaryLink aTerm bTerm
  by_cases h:j.val<m
  · rw [dif_pos h,dif_pos h,dif_pos h]
    by_cases A:i.val=j.val
    · have B:i.val≠j.val+1:=by omega
      simp [A,B]
    · simp [A]
  · simp [h]

private theorem prod_one_off_coordinate (N:ℕ)(j:Fin N)(c:ℂ):
    (∏i:Fin N,if i=j then c else 1)=c:=by
  rw [prod_ite_eq_of_mem' _ j (fun _=>c) (mem_univ j)]

theorem aTerm_on_lower (i j:Fin (m+1))(v:Normals m):
    D.aTerm i j v=if j=i then D.leftBoundary i.val*Complex.exp (edgeExtended v i.val) else 1:=by
  by_cases E:j=i
  · subst j
    unfold aTerm
    by_cases h:i.val<m
    · rw [dif_pos h,if_pos rfl,if_pos rfl]
      unfold edgeAValue edgeExtended
      rw [dif_pos h]
    · have F:i.val=m:=by have I:=i.isLt;omega
      simp [F,D.left_boundary_end,edgeExtended_last_zero]
  · have F:i.val≠j.val:=fun eq=>E (Fin.ext eq.symm)
    unfold aTerm
    simp [F,E]

theorem aTerm_lower_row (i:Fin (m+1))(v:Normals m):
    (∏j,D.aTerm i j v)=D.leftBoundary i.val*Complex.exp (edgeExtended v i.val):=by
  simp_rw [D.aTerm_on_lower]
  exact prod_one_off_coordinate (m+1) i _

theorem bTerm_lower_zero (v:Normals m):
    (∏j,D.bTerm (0:Fin (m+1)) j v)=1:=by
  have H(j:Fin (m+1)):D.bTerm (0:Fin (m+1)) j v=1:=by
    unfold bTerm
    have E:((0:Fin (m+1)).val)≠j.val+1:=by simp
    simp [E]
  simp [H]

theorem bTerm_on_lower_succ (i:Fin m)(j:Fin (m+1))(v:Normals m):
    D.bTerm i.succ j v=if j=i.castSucc then D.rightBoundary (i.val+1)*Complex.exp (v (rightEdge i)) else 1:=by
  by_cases E:j=i.castSucc
  · subst j
    unfold bTerm
    simp [i.isLt,edgeBValue]
  · have F:i.succ.val≠j.val+1:=by
      intro eq
      apply E
      apply Fin.ext
      simp only [Fin.val_castSucc,Fin.val_succ] at eq ⊢
      omega
    have G:i.val≠j.val:=by intro q;apply F;simp [q]
    unfold bTerm
    simp [G,E]

theorem bTerm_lower_succ (i:Fin m)(v:Normals m):
    (∏j,D.bTerm i.succ j v)=D.rightBoundary (i.val+1)*Complex.exp (v (rightEdge i)):=by
  simp_rw [D.bTerm_on_lower_succ]
  exact prod_one_off_coordinate (m+1) i.castSucc _

theorem boundary_lower_zero_product(v:Normals m):
    (∏j,D.boundaryLink (0:Fin (m+1)) j v)=D.leftBoundary 0*Complex.exp (edgeExtended v 0):=by
  simp_rw [D.boundaryLink_two_terms]
  rw [prod_mul_distrib,D.aTerm_lower_row,D.bTerm_lower_zero,mul_one]
  rfl

theorem boundary_lower_succ_product(i:Fin m)(v:Normals m):
    (∏j,D.boundaryLink i.succ j v)=
      (D.leftBoundary (i.val+1)*Complex.exp (edgeExtended v (i.val+1)))*
        (D.rightBoundary (i.val+1)*Complex.exp (v (rightEdge i))):=by
  simp_rw [D.boundaryLink_two_terms]
  rw [prod_mul_distrib,D.aTerm_lower_row,D.bTerm_lower_succ]
  rfl

theorem boundary_upper_pair_product(j:Fin m)(v:Normals m):
    (∏i,D.boundaryLink i j.castSucc v)=D.edgeAValue j v*D.edgeBValue j v:=by
  simp_rw [D.boundaryLink_two_terms]
  rw [prod_mul_distrib]
  have A(i:Fin (m+1)):D.aTerm i j.castSucc v=if i=j.castSucc then D.edgeAValue j v else 1:=by
    unfold aTerm
    simp only [Fin.val_castSucc,dif_pos j.isLt]
    by_cases E:i=j.castSucc
    · subst i;simp
    · have H:i.val≠j.val:=fun eq=>E (Fin.ext eq)
      simp [E,H]
  have B(i:Fin (m+1)):D.bTerm i j.castSucc v=if i=j.succ then D.edgeBValue j v else 1:=by
    unfold bTerm
    simp only [Fin.val_castSucc,dif_pos j.isLt]
    by_cases E:i=j.succ
    · subst i;simp
    · have H:i.val≠j.val+1:=fun eq=>E (Fin.ext eq)
      simp [E,H]
  simp_rw [A,B,prod_one_off_coordinate]

theorem boundary_upper_spectator_product(v:Normals m):
    (∏i,D.boundaryLink i (Fin.last m) v)=1:=by
  simp [boundaryLink]

#print axioms boundary_lower_succ_product
#print axioms boundary_upper_pair_product
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

