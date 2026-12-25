import AdS4CFT3.DibaryonNormalJacobi
/-! First derivative of the actual determinant along an arbitrary matrix
curve at the identity, proved by comparing every entry jet to its tangent
line. This is used so that time–space entries of the DBI determinant may
vary without setting them artificially to zero. -/
noncomputable section
namespace AdS4CFT3.DeterminantJet
open Matrix
open scoped BigOperators
def Same (f g:ℝ→ℝ):Prop:=f 0=g 0 ∧ ∃v:ℝ,HasDerivAt f v 0 ∧ HasDerivAt g v 0
theorem constant (c:ℝ):Same (fun _:ℝ=>c) (fun _=>c):=⟨rfl,0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
theorem add {a b c d:ℝ→ℝ} (h:Same a b) (k:Same c d):Same (fun s=>a s+c s) (fun s=>b s+d s):=by
  obtain ⟨v,x,A,B⟩:=h;obtain ⟨w,y,C,D⟩:=k
  exact ⟨congrArg₂ (·+·) v w,x+y,A.fun_add C,B.fun_add D⟩
theorem mul {a b c d:ℝ→ℝ} (h:Same a b) (k:Same c d):Same (fun s=>a s*c s) (fun s=>b s*d s):=by
  obtain ⟨v,x,A,B⟩:=h;obtain ⟨w,y,C,D⟩:=k
  exact ⟨congrArg₂ (·*·) v w,_,A.fun_mul C,by simpa only [v,w] using B.fun_mul D⟩
theorem sum {ι:Type*} (S:Finset ι) (f g:ι→ℝ→ℝ) (h:∀i∈S,Same (f i) (g i)):
    Same (fun s=>∑i∈S,f i s) (fun s=>∑i∈S,g i s):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa using constant 0
  | insert i S hi ih=>simp only [Finset.sum_insert hi];exact add (h i (Finset.mem_insert_self _ _)) (ih fun j hj=>h _ (Finset.mem_insert_of_mem hj))
theorem prod {ι:Type*} (S:Finset ι) (f g:ι→ℝ→ℝ) (h:∀i∈S,Same (f i) (g i)):
    Same (fun s=>∏i∈S,f i s) (fun s=>∏i∈S,g i s):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa using constant 1
  | insert i S hi ih=>simp only [Finset.prod_insert hi];exact mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj=>h _ (Finset.mem_insert_of_mem hj))
theorem determinant {ι:Type*} [Fintype ι] [DecidableEq ι] (f g:ℝ→Matrix ι ι ℝ)
    (h:∀i j,Same (fun s=>f s i j) (fun s=>g s i j)):Same (fun s=>(f s).det) (fun s=>(g s).det):=by
  simp only [Matrix.det_apply'];apply sum;intro σ _;apply mul (constant _)
  exact prod _ _ _ (fun i _=>h _ _)
set_option backward.isDefEq.respectTransparency.types false in
theorem derivative {ι:Type*} [Fintype ι] [DecidableEq ι] (f:ℝ→Matrix ι ι ℝ) (V:Matrix ι ι ℝ)
    (f0:f 0=1) (h:∀i j,HasDerivAt (fun s=>f s i j) (V i j) 0):
    HasDerivAt (fun s=>(f s).det) V.trace 0:=by
  have e:=determinant f (fun s:ℝ=>1+s • V) (fun i j=>show Same _ _ from
    ⟨by simp [f0],V i j,h i j,by change HasDerivAt (fun s:ℝ=>(1:Matrix ι ι ℝ) i j + s*V i j) (V i j) 0;simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const (V i j)).const_add ((1:Matrix ι ι ℝ) i j))⟩)
  obtain ⟨_,v,hf,hg⟩:=e
  rw [←hg.unique (DibaryonNormalJacobi.det_derivative V)];exact hf
end AdS4CFT3.DeterminantJet
#print axioms AdS4CFT3.DeterminantJet.derivative
