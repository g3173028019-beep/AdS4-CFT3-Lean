import AdS4CFT3.MonopoleWeakDirac
/-! Finite angular blocks in the actual charged L² space. Polynomial evaluation and
Lagrange interpolation give both inclusions; completeness detects *every* weak vector. -/
noncomputable section
namespace AdS4CFT3.MonopoleEdgeSpan
open Polynomial OneLoop.Frame OneLoop.MatrixModes MonopoleWeakCharge MonopoleWeakDirac
open scoped BigOperators
def block (l:ℕ) (r:Fin (l+1)):Submodule ℂ Hilb:=
  Submodule.span ℂ (Set.range (fun j:Fin (l+1)=>embed (Y l (r,j))))
instance block_finite (l:ℕ) (r:Fin (l+1)):FiniteDimensional ℂ (block l r):=
  Module.Finite.span_of_finite ℂ (Set.finite_range _)
theorem rank (l:ℕ) (r:Fin (l+1)):Module.finrank ℂ (block l r)=l+1:=by
  have h:LinearIndependent ℂ (fun j:Fin (l+1)=>Y l (r,j)):=(shell_independent l).comp (fun j=>(r,j)) (by intro a b e;exact congrArg Prod.snd e)
  exact (finrank_span_eq_card (h.map' embed.toLinearMap (LinearMap.ker_eq_bot.mpr faithful))).trans (Fintype.card_fin (l+1))
private theorem evaluated (q:S3) (z:ℂ) (r s:ℕ):
    (p (qa q) (qb q) (qc q) (qd q) r s).eval z=actual z r s q:=by
  have a (x y:ℂ) (v:H):aCL x y v=x*((v.re:ℂ)-Complex.I*v.imK)+y*(-Complex.I*v.imI+v.imJ):=rfl
  have b (x y:ℂ) (v:H):bCL x y v=x*(-Complex.I*v.imI-v.imJ)+y*((v.re:ℂ)+Complex.I*v.imK):=rfl
  unfold p;simp only [eval_mul,eval_pow,eval_add,eval_C,eval_X]
  change (aCL 1 0 q.val+z*aCL 0 1 q.val)^r*(bCL 1 0 q.val+z*bCL 0 1 q.val)^s=
    (aCL 1 z q.val)^r*(bCL 1 z q.val)^s
  simp [a,b]

theorem expansion (l:ℕ) (r:Fin (l+1)) (z:ℂ):actual z r.val (l-r.val)=
    ∑j:Fin (l+1),z^j.val • Y l (r,j):=by
  ext q
  let P:=p (qa q) (qb q) (qc q) (qd q) r.val (l-r.val)
  have hd:P.natDegree≤l:=natDegree_le_iff_coeff_eq_zero.mpr (by
    intro n hn;change (p (qa q) (qb q) (qc q) (qd q) r.val (l-r.val)).coeff n=0
    rw [←coeff_at,coefficient_beyond _ _ n (by have:=r.isLt;omega)];rfl)
  rw [←evaluated];change P.eval z=_
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Y,coeff_at,Fin.sum_univ_eq_sum_range]
  rw [←Fin.sum_univ_eq_sum_range (fun j=>P.coeff j*z^j)]
  apply Finset.sum_congr rfl;intro j _;exact mul_comm _ _

theorem actual_mem (l:ℕ) (r:Fin (l+1)) (z:ℂ):embed (actual z r.val (l-r.val))∈block l r:=by
  rw [expansion,map_sum];apply Submodule.sum_mem;intro i _
  rw [map_smul];exact (block l r).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
theorem block_le {S:Submodule ℂ Hilb} (l:ℕ) (r:Fin (l+1)) (h:∀z,embed (actual z r.val (l-r.val))∈S):block l r≤S:=by
  apply Submodule.span_le.mpr;rintro _ ⟨j,rfl⟩
  change embed ((p qa qb qc qd r.val (l-r.val)).coeff j.val)∈S
  rw [interpolation,map_sum];apply S.sum_mem;intro i _;rw [map_smul];exact S.smul_mem _ (h _)
theorem testing_zero {v:Hilb} (h:∀z r s,inner ℂ v (embed (actual z r s))=0):v=0:=by
  let L:=innerSL ℂ v
  have le:actualL2≤L.ker:=by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr;rintro _ ⟨z,r,s,rfl⟩;exact h z r s
  have T:(⊤:Submodule ℂ Hilb)≤L.ker:=by
    rw [←actual_L2_complete];exact actualL2.topologicalClosure_minimal le L.isClosed_ker
  exact inner_self_eq_zero.mp (T (Submodule.mem_top : v∈⊤))
end AdS4CFT3.MonopoleEdgeSpan
#print axioms AdS4CFT3.MonopoleEdgeSpan.testing_zero
#print axioms AdS4CFT3.MonopoleEdgeSpan.actual_mem
