import AdS4CFT3.M2AllRankProtectedTriangleColors
/-!
# All finite-N quadratic triangle graphs exactly reproduce the actual
ordered three-site correlator, including the original leader choice.

The physical slots at each site are its two matrix indices. The
three actual leader edges are the outgoing edge of site 0, the
outgoing edge of site 1, and the incoming edge of site 0. Reversing
the last edge exchanges its two color indices and exactly restores
the clockwise factor used in the existing trueTriangle sum.
-/
noncomputable section
open scoped Classical
open Finset AdS4CFT3.M2FIRankTwo.Ordered
namespace AdS4CFT3.M2AllRankOrdered
variable {N:ℕ}

def triangleOutSlot (w:TriangleChoice) (i:Fin 3):Fin 6:=triangleSlotEquiv (i,w i)
def triangleInSlot (w:TriangleChoice) (i:Fin 3):Fin 6:=triangleSlotEquiv (i,!w i)

lemma triangle_slot_strict (p q:TriangleSlot) (H:p.1 < q.1):
    triangleSlotEquiv p < triangleSlotEquiv q:=by
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  change i.val < j.val at H
  cases b <;>cases c <;>
    simp only [triangleSlotEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,
      finProdFinEquiv,triangleBitEquiv,Fin.lt_def] <;>
    norm_num <;>omega

lemma triangle_slot_order (p q:TriangleSlot) (H:p.1≠q.1):
    triangleSlotEquiv p < triangleSlotEquiv q ↔ p.1 < q.1:=by
  constructor
  · intro h
    by_contra K
    have P:q.1 < p.1:=lt_of_le_of_ne (le_of_not_gt K) (Ne.symm H)
    exact (not_lt_of_ge (triangle_slot_strict q p P).le) h
  · exact triangle_slot_strict p q

lemma triangle_out_leader_iff (w:TriangleChoice) (i:Fin 3):
    triangleOutSlot w i∈leaders (liftTriangleChoice w)↔i < nextSite i:=by
  simp only [triangleOutSlot,leaders,mem_filter,mem_univ,true_and,lift_triangle_choice_apply,
    pairingRule,ite_eq_left rfl]
  exact triangle_slot_order _ _ (Ne.symm (next_distinct i))

lemma triangle_in_leader_iff (w:TriangleChoice) (i:Fin 3):
    triangleInSlot w i∈leaders (liftTriangleChoice w)↔i < nextSite.symm i:=by
  simp only [triangleInSlot,leaders,mem_filter,mem_univ,true_and,lift_triangle_choice_apply,
    pairingRule,Bool.not_eq_self,ite_false]
  exact triangle_slot_order _ _ (Ne.symm (prev_distinct i))

lemma triangle_actual_leaders (w:TriangleChoice):
    leaders (liftTriangleChoice w)={triangleOutSlot w 0,triangleOutSlot w 1,triangleInSlot w 0}:=by
  ext j
  obtain ⟨⟨i,b⟩,rfl⟩:=triangleSlotEquiv.surjective j
  by_cases B:b=w i
  · subst b
    change triangleOutSlot w i ∈ _ ↔ _
    rw [triangle_out_leader_iff]
    fin_cases i <;> norm_num [triangleOutSlot,triangleInSlot,nextSite]
  · have B':b= !(w i):=triangle_bit_other b (w i) B
    subst b
    change triangleInSlot w i ∈ _ ↔ _
    rw [triangle_in_leader_iff]
    fin_cases i <;> norm_num [triangleOutSlot,triangleInSlot,nextSite]

def triangleGraphFactor (x:Fin N→ℝ) (y:Fin 3→Spinor) (w:TriangleChoice)
    (p:TriangleColor N) (i:Fin 6):ℂ:=
  kernel x y (quadraticTriangleNetwork.site i)
    (quadraticTriangleNetwork.site ((liftTriangleChoice w).val i))
    (triangleActualColors w p i)
    (triangleActualColors w p (quadraticTriangleNetwork.loop i))

lemma triangle_graph_out_factor (x:Fin N→ℝ) (y:Fin 3→Spinor) (w:TriangleChoice)
    (p:TriangleColor N) (i:Fin 3):
    triangleGraphFactor x y w p (triangleOutSlot w i)=
      kernel x y i (nextSite i) p.1 p.2:=by
  simp [triangleGraphFactor,triangleOutSlot,pairingRule]

lemma triangle_graph_in_factor (x:Fin N→ℝ) (y:Fin 3→Spinor) (w:TriangleChoice)
    (p:TriangleColor N) (i:Fin 3):
    triangleGraphFactor x y w p (triangleInSlot w i)=
      kernel x y i (nextSite.symm i) p.2 p.1:=by
  simp [triangleGraphFactor,triangleInSlot,pairingRule]

theorem actual_triangle_graph_weight (x:Fin N→ℝ) (y:Fin 3→Spinor) (w:TriangleChoice)
    (p:TriangleColor N):
    topologicalGraph x quadraticTriangleNetwork y (liftTriangleChoice w) (triangleActualColors w p)=
      kernel x y 0 1 p.1 p.2*kernel x y 1 2 p.1 p.2*kernel x y 2 0 p.1 p.2:=by
  change (∏i∈leaders (liftTriangleChoice w),triangleGraphFactor x y w p i)=_
  rw [triangle_actual_leaders,prod_insert,prod_insert,prod_singleton]
  · rw [triangle_graph_out_factor,triangle_graph_out_factor,triangle_graph_in_factor]
    change kernel x y 0 1 p.1 p.2*(kernel x y 1 2 p.1 p.2*kernel x y 0 2 p.2 p.1)=_
    norm_num [kernel] <;> ring
  · simp [triangleOutSlot,triangleInSlot]
  · simp [triangleOutSlot,triangleInSlot]

lemma triangle_actual_color_sum (x:Fin N→ℝ) (y:Fin 3→Spinor) (w:TriangleChoice):
    (∑u:Coloring N 6,if validColors quadraticTriangleNetwork (liftTriangleChoice w) u then
      topologicalGraph x quadraticTriangleNetwork y (liftTriangleChoice w) u else 0)=
      ∑p:TriangleColor N,
        kernel x y 0 1 p.1 p.2*kernel x y 1 2 p.1 p.2*kernel x y 2 0 p.1 p.2:=by
  let ok:=validColors (N:=N) quadraticTriangleNetwork (liftTriangleChoice w)
  let g:=fun u:Coloring N 6=>if ok u then
      topologicalGraph x quadraticTriangleNetwork y (liftTriangleChoice w) u else 0
  change (∑u:Coloring N 6,g u)=_
  rw [←Fintype.sum_subtype_add_sum_subtype ok g]
  have Z:(∑u:{u:Coloring N 6//¬ok u},g u.val)=0:=by
    apply sum_eq_zero
    intro u _
    exact ite_eq_right u.property
  rw [Z,add_zero,←Equiv.sum_comp (triangleCompatibleColorEquiv (N:=N) w)]
  apply sum_congr rfl
  intro p _
  change (if ok (triangleActualColors w p) then _ else 0)=_
  rw [ite_eq_left (actual_triangle_colors_compatible w p)]
  exact actual_triangle_graph_weight x y w p

theorem actual_full_ordered_triangle (x:Fin N→ℝ) (y:Fin 3→Spinor):
    fullOrdered x quadraticTriangleNetwork y=trueTriangle x y:=by
  rw [actual_triangle_sewing_expansion]
  unfold trueTriangle
  simp only [triangle_actual_color_sum,individual_cycle]

theorem actual_full_charged_triangle (ζ:ℝ) (y:Fin 3→Spinor) (φ:Fin 3→ℝ):
    normalized ζ (fun x:Fin N→ℝ=>fullCharged x φ quadraticTriangleNetwork y)=
      2*triangleFlavor y*normalized ζ (fun x:Fin N→ℝ=>(quadraticWick x:ℂ)):=by
  simp_rw [all_closed_transport_drops,actual_full_ordered_triangle]
  exact actual_stress_triangle ζ y

end AdS4CFT3.M2AllRankOrdered
