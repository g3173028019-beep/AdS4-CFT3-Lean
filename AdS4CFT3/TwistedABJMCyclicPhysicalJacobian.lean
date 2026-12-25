import AdS4CFT3.TwistedABJMCyclicJacobianCharacters
import AdS4CFT3.TwistedABJMCyclicTangentScore
/-! # Actual four-flavor tangent Jacobian on a d-fold orbit
Differentiate the two logarithmic Bethe rows: the four blocks are
k−row sums, +g, −gᵀ, k+column sums. On a lift the two off-diagonal
blocks involve *opposite* cyclic characters. The constant sector is
exactly d times the quotient Jacobian, whereas all d−1 transverse
determinants are retained explicitly. No inverse at a singular sheet. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Matrix Complex
variable {d:ℕ}[NeZero d]{ω:ℂ}{J:Type*}[Fintype J]

def edgeJacobian (k:ℂ)(g:J→J→ℂ):Matrix (J⊕J) (J⊕J) ℂ:=Matrix.of fun i j=>match i,j with
  | .inl a,.inl b=>if a=b then k-∑v:J,g a v else 0
  | .inl a,.inr b=>g a b
  | .inr a,.inl b=> -g b a
  | .inr a,.inr b=>if a=b then k+∑v:J,g v a else 0

def originalLogJacobian (k:ℂ)(Y:Flavors)(u v:J→ℂ):Matrix (J⊕J) (J⊕J) ℂ:=
  edgeJacobian k (fun i j=>tangentEdge Y (v j/u i))

def physicalSheetEdges (ω:ℂ)(Y:Flavors)(u v:J→ℂ)(s:Fin d)(i j:J):ℂ:=
  tangentEdge Y (sheet ω s (v j/u i))

def sheetEntry (k:ℂ)(g:Fin d→J→J→ℂ)(s:Fin d):Matrix (J⊕J) (J⊕J) ℂ:=Matrix.of fun i j=>match i,j with
  | .inl a,.inl b=>if s=0∧a=b then k-∑j:J,∑n:Fin d,g n a j else 0
  | .inl a,.inr b=>g s a b
  | .inr a,.inl b=> -g (-s) b a
  | .inr a,.inr b=>if s=0∧a=b then k+∑i:J,∑n:Fin d,g n i a else 0

def joinLabels:(J⊕J)×Fin d≃(J×Fin d)⊕(J×Fin d) where
  toFun:=fun p=>match p.1 with | .inl i=>.inl (i,p.2) | .inr j=>.inr (j,p.2)
  invFun:=fun p=>match p with | .inl q=>(.inl q.1,q.2) | .inr q=>(.inr q.1,q.2)
  left_inv:=by rintro ⟨i,s⟩;cases i <;>rfl
  right_inv:=by intro i;cases i <;>rfl

theorem subtract_sheet (h:IsPrimitiveRoot ω d)(s t:Fin d)(x y:ℂ):
    sheet ω t y/sheet ω s x=sheet ω (t-s) (y/x):=by
  have a:ω^(t-s).val*ω^s.val=ω^t.val:=by
    have power(q:ℕ):ω^(q%d)=ω^q:=by rw [h.eq_orderOf,pow_mod_orderOf]
    have base(i j:Fin d):ω^(i+j).val=ω^i.val*ω^j.val:=by
      rw [Fin.val_add,power,pow_add]
    rw [←base,sub_add_cancel]
  simp only [sheet,div_eq_mul_inv,_root_.mul_inv_rev,←a]
  have nz:ω^s.val≠0:=pow_ne_zero _ (h.ne_zero (NeZero.ne d));field_simp [nz]

theorem site_slope_sum (h:IsPrimitiveRoot ω d)(Y:Flavors)(u v:J→ℂ)(i j:J)(s:Fin d):
    (∑t:Fin d,tangentEdge Y (sheet ω t (v j)/sheet ω s (u i)))=∑t:Fin d,physicalSheetEdges ω Y u v t i j:=by
  simp only [subtract_sheet h,physicalSheetEdges]
  exact (Equiv.subRight s).sum_comp (fun t=>tangentEdge Y (sheet ω t (v j/u i)))

theorem site_slope_reverse_sum (h:IsPrimitiveRoot ω d)(Y:Flavors)(u v:J→ℂ)(i j:J)(s:Fin d):
    (∑t:Fin d,tangentEdge Y (sheet ω s (v j)/sheet ω t (u i)))=∑t:Fin d,physicalSheetEdges ω Y u v t i j:=by
  simp only [subtract_sheet h,physicalSheetEdges]
  exact (Equiv.subLeft s).sum_comp (fun t=>tangentEdge Y (sheet ω t (v j/u i)))

theorem equality_with_original_Jacobian (h:IsPrimitiveRoot ω d)(k:ℂ)(Y:Flavors)(u v:J→ℂ):
    (originalLogJacobian k Y (spread ω u:J×Fin d→ℂ) (spread ω v)).submatrix joinLabels joinLabels=
      cyclicTangent (sheetEntry k (physicalSheetEdges ω Y u v)):=by
  ext p q;rcases p with ⟨node,s⟩;rcases q with ⟨node',t⟩
  have diag(i j:J):((i,s)=(j,t))↔t-s=0∧i=j:=by
    rw [Prod.mk.injEq,sub_eq_zero];constructor <;>rintro ⟨a,b⟩
    · exact ⟨b.symm,a⟩
    · exact ⟨b,a.symm⟩
  cases node with
  | inl i=>
    cases node' with
    | inl j=>
      simp only [Matrix.submatrix_apply,originalLogJacobian,edgeJacobian,joinLabels,Equiv.coe_fn_mk,
        cyclicTangent,sheetEntry,Matrix.of_apply,spread,Fintype.sum_prod_type,site_slope_sum h]
      by_cases e:i=j <;>by_cases f:s=t <;>simp_all [Prod.mk.injEq,sub_eq_zero,eq_comm]
    | inr j=>exact congrArg (tangentEdge Y) (subtract_sheet h s t (u i) (v j))
  | inr i=>
    cases node' with
    | inl j=>
      change -tangentEdge Y (sheet ω s (v i)/sheet ω t (u j))= -(physicalSheetEdges ω Y u v (-(t-s)) j i)
      rw [subtract_sheet h,physicalSheetEdges,neg_sub]
    | inr j=>
      simp only [Matrix.submatrix_apply,originalLogJacobian,edgeJacobian,joinLabels,Equiv.coe_fn_mk,
        cyclicTangent,sheetEntry,Matrix.of_apply,spread,Fintype.sum_prod_type,site_slope_reverse_sum h]
      by_cases e:i=j <;>by_cases f:s=t <;>simp_all [Prod.mk.injEq,sub_eq_zero,eq_comm]

theorem constant_character_row (k:ℂ)(g:Fin d→J→J→ℂ):
    characterMode ω (sheetEntry k g) (0:Fin d)=edgeJacobian k (fun i j=>∑t:Fin d,g t i j):=by
  have rev(i j:J):(∑t:Fin d,g (-t) i j)=∑t:Fin d,g t i j:=Equiv.sum_comp (Equiv.neg (Fin d)) (fun t=>g t i j)
  ext a b;cases a <;>cases b <;>simp only [characterMode,sheetEntry,edgeJacobian,Matrix.of_apply,charValue,
    Fin.val_zero,pow_zero,mul_one,ite_and,Finset.sum_ite_eq',mem_univ,ite_true,Finset.sum_neg_distrib,rev]

theorem complex_scale_rows (z k:ℂ)(g:J→J→ℂ):
    edgeJacobian (z*k) (fun i j=>z*g i j)=z • edgeJacobian k g:=by
  ext u v;cases u <;>cases v <;>simp [edgeJacobian,←Finset.mul_sum,mul_sub,mul_add,mul_ite]

theorem true_constant_sector (h:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(Y:Flavors)(u v:J→ℂ)
    (nz:∀a,Y a≠0)(R:∀i j,regular (powered d Y) ((v j/u i)^d)):
    characterMode ω (sheetEntry ((d*κ:ℕ):ℂ) (physicalSheetEdges ω Y u v)) (0:Fin d)=
      (d:ℂ) • originalLogJacobian κ (powered d Y) (quotientPoint d u) (quotientPoint d v):=by
  rw [constant_character_row]
  have e(i j:J):(∑s:Fin d,physicalSheetEdges ω Y u v s i j)=(d:ℂ)*tangentEdge (powered d Y) (v j^d/u i^d):=by
    simpa only [physicalSheetEdges,div_pow] using constant_mode_score h hd Y (v j/u i) (R i j) nz
  simp only [e,Nat.cast_mul,complex_scale_rows,originalLogJacobian,quotientPoint]

/-- Generic character blocks use classical equality on their abstract index,
whereas the original two physical nodes have the constructive sum equality.
A determinant cannot depend on this implementation choice. -/
private theorem det_same_index {K:Type*}[Fintype K](a b:DecidableEq K)(A:Matrix K K ℂ):
    @Matrix.det K a _ ℂ _ A=@Matrix.det K b _ ℂ _ A:=by rw [Subsingleton.elim a b]

theorem all_fixed_sector_jacobians (h:IsPrimitiveRoot ω d)(hd:0<d)(κ:ℕ)(Y:Flavors)(u v:J→ℂ)
    (nz:∀a,Y a≠0)(R:∀i j,regular (powered d Y) ((v j/u i)^d)):
    (originalLogJacobian ((d*κ:ℕ):ℂ) Y (spread ω u:J×Fin d→ℂ) (spread ω v)).det=
      (d:ℂ)^(2*Fintype.card J)*(originalLogJacobian κ (powered d Y) (quotientPoint d u) (quotientPoint d v)).det*
      ∏s∈univ.erase (0:Fin d),(characterMode ω (sheetEntry ((d*κ:ℕ):ℂ) (physicalSheetEdges ω Y u v)) s).det:=by
  rw [←Matrix.det_submatrix_equiv_self (joinLabels (J:=J) (d:=d)),equality_with_original_Jacobian h]
  let B:Fin d→Matrix (J⊕J) (J⊕J) ℂ:=sheetEntry (d:=d) (↑(d*κ):ℂ) (physicalSheetEdges ω Y u v)
  have split:(cyclicTangent (d:=d) B).det=∏s:Fin d,(characterMode ω B s).det:=by
    convert (entire_character_determinant (J:=J⊕J) h B) using 1 <;> first
      | exact det_same_index _ _ _
      | apply Finset.prod_congr rfl;intro s _;exact det_same_index _ _ _
  change (cyclicTangent B).det=_
  rw [split];dsimp only [B]
  rw [←mul_prod_erase univ _ (mem_univ (0:Fin d)),
    true_constant_sector h hd κ Y u v nz R,Matrix.det_smul,Fintype.card_sum,two_mul]

#print axioms equality_with_original_Jacobian
#print axioms all_fixed_sector_jacobians
end AdS4CFT3.Twisted.CyclicSector
