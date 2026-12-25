import AdS4CFT3.D4FluxStackFlavorEigenvectors

/-! # Product of refined characters on the *actual* multi-stack operator space

The occupation coordinates diagonalize the microscopic action on
both matter matrices at each distinct flux value. We allow independent
flavor variables as bookkeeping: one may then set all positive-flux
variables equal, and separately all negative-flux variables equal
for the two physical SU(2) subgroups. The product is a trace on a
space containing general entangled operators, not a product-state
assumption. -/
noncomputable section
namespace AdS4CFT3.D4FluxAllStrataRefinedTrace
open Matrix
open D4FluxAllStrataDressingSpace (Blocks Fields Labels sector dictionary evaluation_cons)
open D4FluxAnyRankFlavorCharacter (symmetricCharacter)
open D4FluxAnyRankWeylCoefficientSpace (States)
open D4FluxStackFlavorEigenvectors (scaled eigen polynomial_eigen sum_eigen)
@[reducible] def Parameters:Blocks→Type
  | []=>Unit
  | _::t=>ℂ×Parameters t
def weight:(t:Blocks)→Parameters t→Labels t→ℂ
  | [],_,_=>1
  | _::t,r,s=>eigen r.1 s.1*weight t r.2 s.2
def scale:(t:Blocks)→Parameters t→Fields t→Fields t
  | [],_,z=>z
  | _::t,r,z=>(scaled r.1 z.1,scale t r.2 z.2)
def answer:(t:Blocks)→Parameters t→ℂ
  | [],_=>1
  | a::t,r=>symmetricCharacter a.1 a.2 r.1*answer t r.2
theorem reweighted (t:Blocks) (r:Parameters t) (q:Labels t→ℂ) (z:Fields t):
    (dictionary t q).val (scale t r z)=(dictionary t (fun s=>weight t r s*q s)).val z := by
  induction t with
  | nil=>cases z;change q ()=1*q ();ring
  | cons a t ih=>
    rcases z with ⟨x,y⟩;rcases r with ⟨l,r⟩
    change (dictionary (a::t) q).val (scaled l x,scale t r y)=_
    rw [evaluation_cons,evaluation_cons]
    apply Finset.sum_congr rfl;intro s _
    rw [polynomial_eigen,ih]
    have E:(fun u=>weight (a::t) (l,r) (s,u)*q (s,u))=eigen l s • (fun u=>weight t r u*q (s,u)):=by
      funext u;change eigen l s*weight t r u*q (s,u)=eigen l s*(weight t r u*q (s,u));ring
    rw [E,map_smul];change _=_*(eigen l s*_);ring
theorem sum_weights (t:Blocks) (r:Parameters t):(∑s:Labels t,weight t r s)=answer t r := by
  induction t with
  | nil=>change (∑_:Unit,(1:ℂ))=1;simp
  | cons a t ih=>
    rcases r with ⟨l,r⟩
    change (∑s:States a.1 a.2×Labels t,eigen l s.1*weight t r s.2)=symmetricCharacter a.1 a.2 l*answer t r
    rw [Fintype.sum_prod_type];simp_rw [←Finset.mul_sum,ih];rw [←Finset.sum_mul,sum_eigen]
local instance labelEq (t:Blocks):DecidableEq (Labels t):=Classical.decEq _
def action (t:Blocks) (r:Parameters t):sector t→ₗ[ℂ]sector t:=
  (dictionary t).conj (diagonal (weight t r)).mulVecLin
theorem microscopic (t:Blocks) (r:Parameters t) (F:sector t) (z:Fields t):
    (action t r F).val z=F.val (scale t r z) := by
  obtain ⟨q,rfl⟩:=(dictionary t).surjective F
  have a:action t r (dictionary t q)=dictionary t (fun s=>weight t r s*q s):=by
    change dictionary t ((diagonal (weight t r)).mulVecLin ((dictionary t).symm (dictionary t q)))=_
    rw [LinearEquiv.symm_apply_apply];congr 1;funext s;simp [Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
  rw [a];exact (reweighted t r q z).symm
theorem trace (t:Blocks) (r:Parameters t):
    LinearMap.trace ℂ (sector t) (action t r)=answer t r := by
  rw [action,LinearMap.trace_conj',Matrix.trace_mulVecLin_eq,Matrix.trace_diagonal,sum_weights]
end AdS4CFT3.D4FluxAllStrataRefinedTrace
#print axioms AdS4CFT3.D4FluxAllStrataRefinedTrace.trace
#print axioms AdS4CFT3.D4FluxAllStrataRefinedTrace.microscopic
