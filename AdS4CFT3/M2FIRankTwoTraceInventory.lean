import AdS4CFT3.M2FIRankTwoSewingFibers
/-! # Exact occupation-number factorization of the rank-two trace Gram matrix
An entry of a holomorphic matrix polynomial is classified by its four
edge occupation numbers. The polynomial associated to a product of traces
has one contribution for each vertex coloring of its cyclic graph.
Combining the two histograms with the factorial Wick measure gives the
original accepted sewing count, including all disconnected contractions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwoColorFlow
open Finset
variable {n:ℕ}

abbrev Kind (n:ℕ):=EdgeColor→Fin (n+1)
def kind (s:Equiv.Perm (Fin n))(x:Word n):Kind n:=fun k=>
  ⟨inventory (leftEdge s x) k,Nat.lt_succ_of_le (by
    simpa [inventory] using Fintype.card_subtype_le (fun i=>leftEdge s x i=k))⟩

def wholeCounts (v:Kind n)(k:EdgeColor):ℕ:=(v k).val
def crossings (v:Kind n):ℕ:=(v (false,true)).val
def traceCoefficient (s:Equiv.Perm (Fin n))(v:Kind n):ℕ:=
  (univ.filter (fun x:Word n=>kind s x=v)).card

theorem key_agreement (s t:Equiv.Perm (Fin n))(x y:Word n):
    inventory (leftEdge s x)=inventory (leftEdge t y) ↔ kind s x=kind t y:=by
  constructor
  · intro eq;funext k;apply Fin.ext;exact congrFun eq k
  · intro eq;exact funext fun k=>congrArg Fin.val (congrFun eq k)

theorem key_crossings (s:Equiv.Perm (Fin n))(x:Word n):
    crossings (kind s x)=flow s x false true:=by
  change inventory (leftEdge s x) (false,true)=_;exact inventory_flow s x false true

theorem slot_condition (s t:Equiv.Perm (Fin n))(x y:Word n)(p:Equiv.Perm (Fin n)):
    (∀i,x i=y (t (p i))∧x (s i)=y (p i)) ↔
      (∀i,leftEdge s x i=rightEdge t y (p i)):=by
  simp only [leftEdge,rightEdge,Prod.mk.injEq]

theorem count_over_vertex_colors (s t:Equiv.Perm (Fin n))(m:ℕ):
    multiplicity s t m=∑x:Word n,∑y:Word n,
      if flow s x false true=m then Fintype.card (Match (leftEdge s x) (rightEdge t y)) else 0:=by
  unfold multiplicity allowed
  rw [Finset.filter_filter,Finset.card_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro x _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro y _
  by_cases same:flow s x false true=m
  · rw [if_pos same,Fintype.card_subtype,Finset.card_filter]
    apply Finset.sum_congr rfl;intro p _
    simp only [same,and_true,slot_condition]
  · simp [same]

theorem sum_by_kind {R:Type*}[AddCommMonoid R](s:Equiv.Perm (Fin n))(F:Kind n→R):
    (∑x:Word n,F (kind s x))=∑v:Kind n,traceCoefficient s v • F v:=by
  have h(v:Kind n):traceCoefficient s v • F v=∑x:Word n,if kind s x=v then F v else 0:=by
    rw [←Finset.sum_filter,Finset.sum_const];rfl
  simp_rw [h];rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _=>by simp)

def sectorEntry (m:ℕ)(u v:Kind n):ℕ:=
  if crossings u=m then if u=v then wickFactor (wholeCounts u) else 0 else 0

theorem occupation_factorization (s t:Equiv.Perm (Fin n))(m:ℕ):
    multiplicity s t m=∑v:Kind n,if crossings v=m then
      wickFactor (wholeCounts v)*traceCoefficient s v*traceCoefficient t v else 0:=by
  have row(x y:Word n):(if flow s x false true=m then
      Fintype.card (Match (leftEdge s x) (rightEdge t y)) else 0)=sectorEntry m (kind s x) (kind t y):=by
    rw [actual_pairing_multiplicity,sectorEntry,key_crossings]
    by_cases e:inventory (leftEdge s x)=inventory (leftEdge t y)
    · have h:kind s x=kind t y:=(key_agreement s t x y).mp e;simp only [e,h,if_true] <;>rfl
    · have h:kind s x≠kind t y:=fun z=>e ((key_agreement s t x y).mpr z);simp [e,h]
  rw [count_over_vertex_colors];simp_rw [row]
  rw [sum_by_kind s (fun u=>∑y:Word n,sectorEntry m u (kind t y))]
  apply Finset.sum_congr rfl;intro u _
  rw [sum_by_kind t (sectorEntry m u)]
  by_cases keep:crossings u=m
  · simp [sectorEntry,keep];ring
  · simp [sectorEntry,keep]

#print axioms occupation_factorization
end AdS4CFT3.M2FIRankTwoColorFlow
