import AdS4CFT3.M2HiggsMixedTraceHamiltonian
import AdS4CFT3.M2LocalContactSymbolBracket
/-! # Restricting the full adjoint color calculus to the k=1 brane slice
At a simultaneous diagonal point a derivative of an arbitrary matrix
word in an off-diagonal direction has exactly one open color link.
The trace closes it only for a diagonal variation. This derives, rather
than assumes, why the gauge-invariant trace brackets restrict without
transverse derivative terms, also on nonregular diagonal configurations. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRestriction
open Finset Matrix MvPolynomial M2LocalSymbol M2HiggsMixedTrace
variable {N:ℕ}
def diagonalVariable :Vars N→Functions N:=Sum.elim
  (fun e=>if e.1=e.2 then X (e.1,false) else 0)
  (fun e=>if e.1=e.2 then X (e.1,true) else 0)
def restrictMap:Symbols N→ₐ[ℝ] Functions N:=MvPolynomial.aeval diagonalVariable
def matrixMap:MatrixSymbol N→+*Matrix (Fin N) (Fin N) (Functions N):=restrictMap.toRingHom.mapMatrix

theorem restricted_field (s:Bool):
    matrixMap (fieldMatrix s:MatrixSymbol N)=Matrix.diagonal fun i:Fin N=>X (i,s):=by
  apply Matrix.ext;intro i j
  change restrictMap ((fieldMatrix s) i j)=_
  cases s <;>by_cases h:i=j <;>simp [restrictMap,fieldMatrix,diagonalVariable,h,Matrix.diagonal_apply]

def matrixWord (N:ℕ)(w:List Bool):MatrixSymbol N:=(w.map fieldMatrix).prod
def traceWord (N:ℕ)(w:List Bool):Symbols N:=(matrixWord N w).trace
def eigenWord (i:Fin N)(w:List Bool):Functions N:=(w.map fun s=>X (i,s)).prod

theorem restricted_word (w:List Bool):matrixMap (matrixWord N w)=Matrix.diagonal (fun i=>eigenWord i w):=by
  induction w with
  | nil=>simp [matrixWord,eigenWord,Matrix.diagonal_one]
  | cons p w ih=>
    change matrixMap (fieldMatrix p*matrixWord N w)=_
    rw [map_mul,restricted_field,ih,Matrix.diagonal_mul_diagonal];rfl

theorem restrict_trace (U:MatrixSymbol N):restrictMap U.trace=(matrixMap U).trace:=
  AddMonoidHom.map_trace restrictMap U
theorem actual_eigenword (w:List Bool):restrictMap (traceWord N w)=∑i:Fin N,eigenWord i w:=by
  rw [traceWord,restrict_trace,restricted_word,Matrix.trace_diagonal]

theorem single_left (x:Fin N→Functions N)(i j:Fin N)(v:Functions N):
    Matrix.diagonal x*Matrix.single i j v=Matrix.single i j (x i*v):=by
  apply Matrix.ext;intro a b;rw [Matrix.diagonal_mul]
  by_cases h:i=a ∧ j=b
  · obtain ⟨rfl,rfl⟩:=h;simp
  · simp [Matrix.single,h]
theorem single_right (x:Fin N→Functions N)(i j:Fin N)(v:Functions N):
    Matrix.single i j v*Matrix.diagonal x=Matrix.single i j (v*x j):=by
  apply Matrix.ext;intro a b;rw [Matrix.mul_diagonal]
  by_cases h:i=a ∧ j=b
  · obtain ⟨rfl,rfl⟩:=h;simp
  · simp [Matrix.single,h]

theorem single_scalar_response (s p:Bool)(i j:Fin N):
    matrixMap (partialMatrix (label s i j) (fieldMatrix p))=
      Matrix.single i j ((if s=p then 1 else 0):Functions N):=by
  by_cases eq:s=p
  · subst p;rw [same_color_derivative]
    change (Matrix.single i j (1:Symbols N)).map restrictMap=_
    rw [Matrix.map_single,map_one,if_pos rfl]
  · have ne:s= !p:=by cases s <;>cases p <;>simp_all
    rw [ne,opposite_color_derivative,map_zero,if_neg (by cases p <;>decide),Matrix.single_zero]

/-- Amplitude of the sole open link of the first variation. To its
left the brane label is i, to its right it is j. -/
def openLink (s:Bool)(i j:Fin N):List Bool→Functions N
  | []=>0
  | p::w=>X (i,p)*openLink s i j w+(if s=p then 1 else 0)*eigenWord j w

theorem first_variation (s:Bool)(i j:Fin N)(w:List Bool):
    matrixMap (partialMatrix (label s i j) (matrixWord N w))=
      Matrix.single i j (openLink s i j w):=by
  induction w with
  | nil=>
    have id0:partialMatrix (label s i j) (1:MatrixSymbol N)=0:=by
      apply Matrix.ext;intro a b;by_cases eq:a=b <;>simp [partialMatrix,Matrix.one_apply,eq]
    change matrixMap (partialMatrix _ (1:MatrixSymbol N))=Matrix.single i j 0
    rw [id0,map_zero,Matrix.single_zero]
  | cons p w ih=>
    change matrixMap (partialMatrix _ (fieldMatrix p*matrixWord N w))=_
    rw [partial_mul,map_add,map_mul,map_mul,restricted_field,ih,single_left,single_scalar_response,
      restricted_word,single_right,←Matrix.single_add];rfl

theorem diagonal_open_link (s:Bool)(i:Fin N)(w:List Bool):
    pderiv (i,s) (eigenWord i w)=openLink s i i w:=by
  induction w with
  | nil=>simp [eigenWord,openLink]
  | cons p w ih=>
    change pderiv (i,s) (X (i,p)*eigenWord i w)=_
    rw [pderiv_mul,ih];by_cases eq:s=p <;>simp [openLink,pderiv_X,Pi.single_apply,eq,eq_comm] <;>ring

theorem other_brane_derivative (s:Bool)(i j:Fin N)(ne:j≠i)(w:List Bool):
    pderiv (i,s) (eigenWord j w)=0:=by
  induction w with
  | nil=>simp [eigenWord]
  | cons p w ih=>
    change pderiv (i,s) (X (j,p)*eigenWord j w)=_
    rw [pderiv_mul,ih,pderiv_X_of_ne (by intro e;exact ne (congrArg Prod.fst e))];ring

theorem derivative_of_restricted_trace (s:Bool)(i:Fin N)(w:List Bool):
    pderiv (i,s) (restrictMap (traceWord N w))=openLink s i i w:=by
  rw [actual_eigenword,map_sum,Finset.sum_eq_single i,diagonal_open_link]
  · intro j hj ne;exact other_brane_derivative s i j ne w
  · simp

theorem diagonal_gradient_only (s:Bool)(w:List Bool):
    matrixMap (gradient s (traceWord N w))=
      Matrix.diagonal (fun i:Fin N=>pderiv (i,s) (restrictMap (traceWord N w))):=by
  apply Matrix.ext;intro i j
  change restrictMap (pderiv (label s j i) ((matrixWord N w).trace))=_
  rw [partial_trace,restrict_trace,first_variation]
  by_cases eq:i=j
  · subst j;rw [Matrix.trace_single_eq_same,Matrix.diagonal_apply_eq,derivative_of_restricted_trace]
  · rw [Matrix.trace_single_eq_of_ne j i (openLink s j i w) (Ne.symm eq),Matrix.diagonal_apply_ne _ eq]

#print axioms actual_eigenword
#print axioms first_variation
#print axioms diagonal_gradient_only
end AdS4CFT3.M2HiggsRestriction

