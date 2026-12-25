import AdS4CFT3.M2AllRankProtectedTraceGramCore
import AdS4CFT3.M2AllRankProtectedTraceNetwork
/-!
# The physical ordered Wick trace kernel equals the exact color Gram
After the already established transport cancellation, the
actual localized graph contributes its genuine positive
oriented forward propagators. The complete sewing inventory
on two opposite null sites then gives the symmetric-edge
feature pairing at each Cartan configuration before averaging.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankTraceGram
open Finset Complex M2AllRankOrdered M2FIRankTwo.Ordered
variable {N n:ℕ}

def edgeWeight (x:Fin N→ℝ) (v:EdgeWord N n):ℝ:=
  ∏i:Fin n,forward x (v i).1 (v i).2/2

lemma edge_weight_positive (x:Fin N→ℝ) (v:EdgeWord N n):0<edgeWeight x v:=by
  unfold edgeWeight
  apply Finset.prod_pos
  intro i _
  apply div_pos _ (by norm_num)
  unfold forward
  linarith [Real.neg_one_lt_tanh ((x (v i).1-x (v i).2)/2)]

lemma edge_weight_perm (x:Fin N→ℝ) (v:EdgeWord N n) (p:TraceType n):
    edgeWeight x (v ∘ p)=edgeWeight x v:=by
  exact Equiv.prod_comp p (fun i=>forward x (v i).1 (v i).2/2)

lemma actual_lift_graph_weight (x:Fin N→ℝ) (s t p:TraceType n) (u v:Coloring N n):
    topologicalGraph x (nullTraceNetwork s t) nullPolarizations (liftNullSewing p) (actualNullColors u v)=
      (edgeWeight x (edgeWord s u):ℂ):=by
  unfold topologicalGraph
  rw [actual_lift_leaders,Finset.prod_map,edgeWeight,Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  have E:(liftNullSewing p).val (leftSlot i)=rightSlot (p i):=by simp [liftNullSewing,leftSlot,rightSlot]
  have F:(nullTraceNetwork s t).site (leftSlot i)=0:=by simp [nullTraceNetwork,leftSlot,nullSite]
  have G:(nullTraceNetwork s t).site (rightSlot (p i))=1:=by simp [nullTraceNetwork,rightSlot,nullSite]
  have I:actualNullColors u v (leftSlot i)=u i:=by simp [actualNullColors,leftSlot,nullColoring]
  have J:actualNullColors u v ((nullTraceNetwork s t).loop (leftSlot i))=u (s i):=by
    simp [actualNullColors,nullTraceNetwork,leftSlot,nullPerm,nullColoring]
  change kernel x nullPolarizations ((nullTraceNetwork s t).site (leftSlot i))
      ((nullTraceNetwork s t).site ((liftNullSewing p).val (leftSlot i))) (actualNullColors u v (leftSlot i))
      (actualNullColors u v ((nullTraceNetwork s t).loop (leftSlot i))) = _
  rw [E,F,G,I,J]
  norm_num [kernel,nullPolarizations,flavor,edgeWord]
  ring

lemma actual_cross_match_sum (x:Fin N→ℝ) (s t:TraceType n) (u:Coloring N n):
    (∑v:Coloring N n,∑p:TraceType n,
      if ∀i:Fin n,(u i,u (s i))=(v (t.symm (p i)),v (p i))
      then (edgeWeight x (edgeWord s u):ℂ) else 0)=
    ((edgeWeight x (edgeWord s u)*traceFeature t (edgeWord s u)):ℂ):=by
  unfold traceFeature
  push_cast
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  unfold symCount
  rw [Complex.ofReal_sum,mul_sum]
  let E:TraceType n≃TraceType n:=Equiv.mulLeft t
  rw [←Equiv.sum_comp E]
  apply sum_congr rfl
  intro p _
  have H:(∀i:Fin n,(u i,u (s i))=(v (t.symm ((E p) i)),v ((E p) i)))↔
      edgeWord t v ∘ p=edgeWord s u:=by
    constructor
    · intro P
      funext i
      have Q:=P i
      change (u i,u (s i))=(v (t.symm (t (p i))),v (t (p i))) at Q
      simpa only [edgeWord,Function.comp_apply,t.symm_apply_apply] using Q.symm
    · intro P i
      have Q:=congrFun P i
      change (v (p i),v (t (p i)))=(u i,u (s i)) at Q
      change (u i,u (s i))=(v (t.symm (t (p i))),v (t (p i)))
      simpa only [t.symm_apply_apply] using Q.symm
  rw [if_congr H rfl rfl]
  split_ifs <;>simp

theorem actual_two_site_wick_sewn (x:Fin N→ℝ) (s t:TraceType n):
    fullOrdered x (nullTraceNetwork s t) nullPolarizations=
      (sewnPair (edgeWeight x) s t:ℂ):=by
  unfold fullOrdered
  let g:=fun m:Sewing (n+n)=>∑u:Coloring N (n+n),
    if validColors (nullTraceNetwork s t) m u
    then topologicalGraph x (nullTraceNetwork s t) nullPolarizations m u else 0
  change (∑m:Sewing (n+n),g m)=_
  rw [←Fintype.sum_subtype_add_sum_subtype (fun m=>networkCross (s:=s) (t:=t) m) g]
  have Z:(∑m:{m:Sewing (n+n)//¬networkCross (s:=s) (t:=t) m},g m.val)=0:=by
    apply sum_eq_zero
    intro m _
    unfold g
    apply sum_eq_zero
    intro u _
    simp [actual_non_cross_zero _ _ _ _ _ m.property]
  rw [Z,add_zero,←Equiv.sum_comp (actualCrossSewingEquiv s t)]
  change (∑p:TraceType n,∑u:Coloring N (n+n),
    if validColors (nullTraceNetwork s t) (liftNullSewing p) u
    then topologicalGraph x (nullTraceNetwork s t) nullPolarizations (liftNullSewing p) u else 0)=_
  have E(p:TraceType n):
      (∑u:Coloring N (n+n),if validColors (nullTraceNetwork s t) (liftNullSewing p) u
        then topologicalGraph x (nullTraceNetwork s t) nullPolarizations (liftNullSewing p) u else 0)=
      ∑u:Coloring N n,∑v:Coloring N n,
        if ∀i:Fin n,(u i,u (s i))=(v (t.symm (p i)),v (p i))
        then (edgeWeight x (edgeWord s u):ℂ) else 0:=by
    rw [←Equiv.sum_comp (actualNullColoringEquiv N n),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    change (if validColors (nullTraceNetwork s t) (liftNullSewing p) (actualNullColors u v)
      then topologicalGraph x (nullTraceNetwork s t) nullPolarizations (liftNullSewing p) (actualNullColors u v) else 0)=_
    rw [propext (actual_lift_compatible s t p u v),actual_lift_graph_weight]
    split_ifs <;>rfl
  simp_rw [E]
  rw [sum_comm]
  unfold sewnPair
  push_cast
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  exact actual_cross_match_sum x s t u

end AdS4CFT3.M2AllRankTraceGram
