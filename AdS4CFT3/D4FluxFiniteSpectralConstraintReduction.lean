import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Finite spectral selection preserves a closed weak constraint

For a finite sum of distinct spectral modes, repeated shifted
operators T−e_j remove all undesired eigenspaces. Thus invariance of
a polynomial constraint-test span under T implies its invariance
under every individual spectral selection. The argument is entirely
finite: it needs no boundedness of the unbounded angular Dirac or
commutation with a limiting series. Orthogonal projections of the
weak annihilator then remain in the weak annihilator. -/
noncomputable section
namespace AdS4CFT3.D4FluxFiniteSpectralConstraintReduction
open scoped InnerProductSpace
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
variable {I:Type*} [DecidableEq I]
variable (T:V→ₗ[ℂ] V) (e:I→ℂ)
def select (i j:I):V→ₗ[ℂ] V:=(e i-e j)⁻¹ • (T-e j • LinearMap.id)
theorem select_at (i j k:I) (v:V) (h:T v=e k • v):
    select T e i j v=((e i-e j)⁻¹*(e k-e j)) • v:=by
  change (e i-e j)⁻¹ • (T v-e j • v)=_
  rw [h,←sub_smul,smul_smul]
theorem select_preserves (C:Submodule ℂ V) (h:∀v∈C,T v∈C)
    (i j:I) (v:V) (hv:v∈C):select T e i j v∈C:=
  C.smul_mem _ (C.sub_mem (h v hv) (C.smul_mem _ hv))
theorem isolate_aux (he:Function.Injective e) (C:Submodule ℂ V)
    (h:∀v∈C,T v∈C) (i:I) (s:Finset I) (his:i∉s) (f:I→V)
    (hf:∀k,T (f k)=e k • f k) (H:(f i+∑k∈s,f k)∈C):f i∈C:=by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty=>simpa using H
  | insert j s hjs IH=>
    have hij:i≠j:=fun E=>his (E.symm ▸ Finset.mem_insert_self j s)
    have his':i∉s:=fun hk=>his (Finset.mem_insert_of_mem hk)
    let g:I→V:=fun k=>select T e i j (f k)
    have hg (k:I):g k=((e i-e j)⁻¹*(e k-e j)) • f k:=select_at T e i j k _ (hf k)
    have Eg:∀k,T (g k)=e k • g k:=by
      intro k;rw [hg,map_smul,hf,smul_comm]
    have G:g j=0:=by simp [hg]
    have E:g i=f i:=by rw [hg,inv_mul_cancel₀ (sub_ne_zero.mpr (fun q=>hij (he q))),one_smul]
    have Cg:(g i+∑k∈s,g k)∈C:=by
      have Q:=select_preserves T e C h i j _ H
      rw [map_add,map_sum,Finset.sum_insert hjs] at Q
      change g i+(g j+∑k∈s,g k)∈C at Q
      simpa only [G,zero_add] using Q
    have R:=IH his' g Eg Cg
    rwa [E] at R
theorem isolate (he:Function.Injective e) (C:Submodule ℂ V)
    (h:∀v∈C,T v∈C) (i:I) (s:Finset I) (f:I→V)
    (hf:∀k,T (f k)=e k • f k) (hi:i∈s) (H:(∑k∈s,f k)∈C):f i∈C:=by
  have HS:(f i+∑k∈s.erase i,f k)∈C:=by
    rw [add_comm,Finset.sum_erase_add _ _ hi]
    exact H
  exact isolate_aux T e he C h i (s.erase i) (Finset.notMem_erase _ _) f hf HS
end D4FluxFiniteSpectralConstraintReduction
#print axioms AdS4CFT3.D4FluxFiniteSpectralConstraintReduction.isolate
