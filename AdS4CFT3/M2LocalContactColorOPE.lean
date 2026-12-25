import AdS4CFT3.M2LocalContactNormalOrder
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
/-! # Exact color sums for arbitrary finite-rank ordered protected multi-traces
These paths expand matrix multiplication itself. Their ends are joined
only within each prescribed trace, never across sites. The OPE pairs
the two resulting lists and leaves an actual color-summed product of
operators for every partial matching including disconnected contacts. -/
noncomputable section
namespace AdS4CFT3.M2LocalContact
open Finset
variable {σ τ A:Type*}[Ring A][Algebra ℝ A]
abbrev IndexPair (n:ℕ):=Fin n×Fin n
abbrev Entry (n:ℕ)(σ:Type*):=σ×IndexPair n

def colors (n:ℕ):List (Fin n):=List.ofFn id
theorem color_sum {A:Type*}[AddCommMonoid A]{n:ℕ}(f:Fin n→A):
    sumL (colors n) f=∑i:Fin n,f i:=by simp [sumL,colors,List.map_ofFn,List.sum_ofFn]

def pack {n:ℕ}(x:Entry n σ→A)(p:σ):Matrix (Fin n) (Fin n) A:=fun i j=>x (p,(i,j))
def matrixWord {n:ℕ}(x:Entry n σ→A)(w:List σ):Matrix (Fin n) (Fin n) A:=
  (w.map (pack x)).prod

def paths {n:ℕ} : List σ→Fin n→Fin n→List (List (Entry n σ))
  | [],i,j=>if i=j then [[]] else []
  | p::w,i,j=>(colors n).flatMap fun k=>(paths w k j).map (fun u=>(p,(i,k))::u)

theorem path_is_matrix_entry {n:ℕ}(x:Entry n σ→A)(w:List σ)(i j:Fin n):
    sumL (paths w i j) (word x)=matrixWord x w i j:=by
  induction w generalizing i j with
  | nil=>by_cases e:i=j <;> simp [paths,e,matrixWord,Matrix.one_apply]
  | cons p w ih=>
    rw [paths,sum_flat]
    simp only [sum_map,word_cons,sum_left,ih,color_sum]
    simp only [matrixWord,List.map_cons,List.prod_cons,Matrix.mul_apply,pack]

def cycles {n:ℕ}(w:List σ):List (List (Entry n σ)):=(colors n).flatMap (fun i=>paths w i i)
theorem cycle_is_literal_trace {n:ℕ}(x:Entry n σ→A)(w:List σ):
    sumL (cycles w) (word x)=(matrixWord x w).trace:=by
  rw [cycles,sum_flat];simp only [path_is_matrix_entry,color_sum];rfl

def joinWords {ι:Type*}(l r:List (List ι)):List (List ι):=
  l.flatMap (fun u=>r.map (fun v=>u++v))
theorem join_is_operator_product {ι:Type*}(x:ι→A)(l r:List (List ι)):
    sumL (joinWords l r) (word x)=sumL l (word x)*sumL r (word x):=by
  rw [joinWords,sum_flat]
  simp only [sum_map,word_append,sum_left,sum_right]

def tracePaths (n:ℕ):List (List σ)→List (List (Entry n σ))
  | []=>[[]]
  | w::s=>joinWords (cycles w) (tracePaths n s)

def orderedMultiTrace {n:ℕ}(x:Entry n σ→A)(sites:List (List σ)):A:=
  (sites.map (fun w=>(matrixWord x w).trace)).prod

theorem path_sum_is_multitrace {n:ℕ}(x:Entry n σ→A)(sites:List (List σ)):
    sumL (tracePaths n sites) (word x)=orderedMultiTrace x sites:=by
  induction sites with
  | nil=>simp [tracePaths,orderedMultiTrace]
  | cons w sites ih=>
    rw [tracePaths,join_is_operator_product,cycle_is_literal_trace,ih];rfl

/-- Labeled colors and genuinely ordered matrix trace operators, with
all cross contacts and no within-site Wick contraction assumption. -/
def colorProduct {n:ℕ}(x:Entry n σ→A)(y:Entry n τ→A)(c:Entry n σ→Entry n τ→ℝ)
    (s:List (List σ))(t:List (List τ)):A:=
  sumL (tracePaths n s) (fun u=>sumL (tracePaths n t) (fun v=>
    sumL (productTable c u v) (value x y)))

theorem exact_color_ope {n:ℕ}(x:Entry n σ→A)(y:Entry n τ→A)(c:Entry n σ→Entry n τ→ℝ)
    (contact:∀a b,x a*y b=y b*x a+c a b • (1:A))(s:List (List σ))(t:List (List τ)):
    orderedMultiTrace x s*orderedMultiTrace y t=colorProduct x y c s t:=by
  rw [colorProduct];simp only [←exact_word_product x y c contact,sum_left,sum_right,path_sum_is_multitrace]

/-- A cyclic matrix word need not be treated as a commutative trace:
the expansion keeps every originally prescribed order; exchanges
between the two traces give precisely the OPE contact remainder. -/
theorem exact_single_trace_ope {n:ℕ}(x:Entry n σ→A)(y:Entry n τ→A)(c:Entry n σ→Entry n τ→ℝ)
    (contact:∀a b,x a*y b=y b*x a+c a b • (1:A))(u:List σ)(v:List τ):
    (matrixWord x u).trace*(matrixWord y v).trace=colorProduct x y c [u] [v]:=by
  simpa [orderedMultiTrace] using exact_color_ope x y c contact [u] [v]

#print axioms path_sum_is_multitrace
#print axioms exact_color_ope
end AdS4CFT3.M2LocalContact

