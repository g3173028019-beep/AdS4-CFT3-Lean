import AdS4CFT3.M2AllRankTriangleSewings
/-!
# The actual six-slot closed network of three quadratic traces

Identify the genuine triangle pairing inventory with the original
fullOrdered network of three literal quadratic trace cycles. Every
same-station edge has zero physical kernel. The remaining sewings
are exactly the eight archived clockwise choices; no diagram is
discarded by a planar approximation.
-/
noncomputable section
open scoped Classical
open Finset
open AdS4CFT3.M2FIRankTwo.Ordered
namespace AdS4CFT3.M2AllRankOrdered

def triangleBitEquiv:Bool≃Fin 2 where
  toFun b:=if b then 1 else 0
  invFun i:=i=1
  left_inv b:=by cases b <;> decide
  right_inv i:=by fin_cases i <;> decide

def triangleSlotEquiv:TriangleSlot≃Fin 6:=
  (Equiv.prodCongr (Equiv.refl (Fin 3)) triangleBitEquiv).trans finProdFinEquiv

def triangleLoop:Equiv.Perm TriangleSlot where
  toFun p:=(p.1,!p.2)
  invFun p:=(p.1,!p.2)
  left_inv p:=by cases p; simp
  right_inv p:=by cases p; simp

def quadraticTriangleNetwork:TraceNetwork 3 6 where
  site:=Prod.fst ∘ triangleSlotEquiv.symm
  loop:=triangleSlotEquiv.permCongr triangleLoop
  localCycle i:=by
    obtain ⟨p,rfl⟩:=triangleSlotEquiv.surjective i
    simp [triangleLoop]

@[simp] lemma quadratic_triangle_site (p:TriangleSlot):
    quadraticTriangleNetwork.site (triangleSlotEquiv p)=p.1:=by
  simp [quadraticTriangleNetwork]

@[simp] lemma quadratic_triangle_loop (p:TriangleSlot):
    quadraticTriangleNetwork.loop (triangleSlotEquiv p)=triangleSlotEquiv (p.1,!p.2):=by
  simp [quadraticTriangleNetwork,triangleLoop]

def triangleCross (m:Sewing 6):Prop:=
  ∀i,quadraticTriangleNetwork.site (m.val i)≠quadraticTriangleNetwork.site i

def liftTrianglePairing (m:GenuineTriangle):Sewing 6:=
  ⟨triangleSlotEquiv.permCongr m.val,by
    constructor
    · intro i
      simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,m.property.1]
      simp
    · intro i H
      apply m.property.2 (triangleSlotEquiv.symm i)
      have E:=congrArg triangleSlotEquiv.symm H
      simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using congrArg Prod.fst E⟩

@[simp] lemma lift_triangle_pairing_apply (m:GenuineTriangle) (p:TriangleSlot):
    (liftTrianglePairing m).val (triangleSlotEquiv p)=triangleSlotEquiv (m.val p):=by
  simp [liftTrianglePairing]

lemma lift_triangle_cross (m:GenuineTriangle):triangleCross (liftTrianglePairing m):=by
  intro i
  obtain ⟨p,rfl⟩:=triangleSlotEquiv.surjective i
  simpa using m.property.2 p

def unliftTrianglePairing (m:{m:Sewing 6//triangleCross m}):GenuineTriangle:=
  ⟨triangleSlotEquiv.permCongr.symm m.val.val,by
    constructor
    · intro p
      change triangleSlotEquiv.symm
        (m.val.val (triangleSlotEquiv (triangleSlotEquiv.symm (m.val.val (triangleSlotEquiv p)))))=p
      rw [triangleSlotEquiv.apply_symm_apply,m.val.property.1,triangleSlotEquiv.symm_apply_apply]
    · intro p
      have H:=m.property (triangleSlotEquiv p)
      simpa [quadraticTriangleNetwork,triangleCross] using H⟩

def trianglePairingEquiv:GenuineTriangle≃{m:Sewing 6//triangleCross m} where
  toFun m:=⟨liftTrianglePairing m,lift_triangle_cross m⟩
  invFun:=unliftTrianglePairing
  left_inv m:=Subtype.ext (triangleSlotEquiv.permCongr.symm_apply_apply _)
  right_inv m:=Subtype.ext (Subtype.ext (triangleSlotEquiv.permCongr.apply_symm_apply _))

def liftTriangleChoice (w:TriangleChoice):Sewing 6:=liftTrianglePairing (toGenuine w)

@[simp] lemma lift_triangle_choice_apply (w:TriangleChoice) (p:TriangleSlot):
    (liftTriangleChoice w).val (triangleSlotEquiv p)=triangleSlotEquiv (pairingRule w p):=by
  simp [liftTriangleChoice,toGenuine]

def triangleChoiceEquiv:TriangleChoice≃{m:Sewing 6//triangleCross m}:=
  (Equiv.ofBijective toGenuine eight_distinct_sewings).trans trianglePairingEquiv

theorem actual_nontriangle_zero {N:ℕ} (x:Fin N→ℝ) (y:Fin 3→Spinor)
    (m:Sewing 6) (u:Coloring N 6) (H:¬triangleCross m):
    topologicalGraph x quadraticTriangleNetwork y m u=0:=by
  unfold triangleCross at H
  push_neg at H
  obtain ⟨i,I⟩:=H
  rcases (exactly_one_end m i).2 with J|J
  · unfold topologicalGraph
    apply prod_eq_zero J
    simp [kernel,I]
  · unfold topologicalGraph
    apply prod_eq_zero J
    rw [m.property.1]
    simp [kernel,I]

theorem actual_triangle_sewing_expansion {N:ℕ} (x:Fin N→ℝ) (y:Fin 3→Spinor):
    fullOrdered x quadraticTriangleNetwork y=
      ∑w:TriangleChoice,∑u:Coloring N 6,if validColors quadraticTriangleNetwork (liftTriangleChoice w) u then
        topologicalGraph x quadraticTriangleNetwork y (liftTriangleChoice w) u else 0:=by
  unfold fullOrdered
  let g:=fun m:Sewing 6=>∑u:Coloring N 6,if validColors quadraticTriangleNetwork m u then
    topologicalGraph x quadraticTriangleNetwork y m u else 0
  change (∑m:Sewing 6,g m)=_
  rw [←Fintype.sum_subtype_add_sum_subtype triangleCross g]
  have Z:(∑m:{m:Sewing 6//¬triangleCross m},g m.val)=0:=by
    apply sum_eq_zero
    intro m _
    unfold g
    apply sum_eq_zero
    intro u _
    simp [actual_nontriangle_zero x y m.val u m.property]
  rw [Z,add_zero,←Equiv.sum_comp triangleChoiceEquiv]
  rfl

end AdS4CFT3.M2AllRankOrdered
