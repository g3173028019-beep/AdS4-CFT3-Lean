import AdS4CFT3.M2AllRankProtectedStressEightSlotTransport
/-! Exact multiplicity factors of the actual full eight-slot Wick sum:
each of three four-cycles occurs 16 times; each of three doubled
pair shapes occurs four times. No rank or color sample is used. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
variable {N:ℕ}

def multiplicity (c:Fin 6):ℕ:=if c.val<3 then 16 else 4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exact_shape_multiplicities : ∀c:Fin 6,
    (univ.filter (fun k:Fin 60=>shape k=c)).card=multiplicity c:=by decide

theorem sum_by_shape {A:Type*} [AddCommMonoid A] (f:Fin 6→A):
    (∑k:Fin 60,f (shape k))=∑c:Fin 6,multiplicity c • f c:=by
  calc
    (∑k:Fin 60,f (shape k))=∑c:Fin 6,∑k∈univ.filter (fun k:Fin 60=>shape k=c),f (shape k):=by
      symm
      simpa using (Finset.sum_fiberwise_eq_sum_filter (univ:Finset (Fin 60)) (univ:Finset (Fin 6)) shape (fun k=>f (shape k)))
    _=∑c:Fin 6,multiplicity c • f c:=by
      apply sum_congr rfl; intro c _
      calc _=∑ _k∈univ.filter (fun k:Fin 60=>shape k=c),f c:=by
             apply sum_congr rfl; intro k hk; rw [(mem_filter.mp hk).2]
           _=_:=by rw [sum_const,exact_shape_multiplicities]

set_option maxRecDepth 10000 in
theorem full_ordered_six_shapes (x:Fin N→ℝ) (y:Fin 4→Spinor):
    fullOrdered x stressNetwork y=∑c:Fin 6,multiplicity c • sewingWeight x y (canonicalSewing c):=by
  change (∑m:Sewing 8,sewingWeight x y m)=_
  rw [←Fintype.sum_subtype_add_sum_subtype Cross (sewingWeight x y)]
  have Z:(∑m:{m:Sewing 8//¬Cross m},sewingWeight x y m.val)=0:=by
    apply sum_eq_zero; intro m _; unfold sewingWeight
    apply sum_eq_zero; intro u _
    simp [null_non_cross_zero x y m.val u m.property]
  rw [Z,add_zero,←Equiv.sum_comp actualPairings]
  change (∑ k:Fin 60,sewingWeight x y (sewingOfRow k))=_
  simp_rw [sewing_weight_transport]
  exact sum_by_shape (fun c=>sewingWeight x y (canonicalSewing c))

end AdS4CFT3.M2AllRankProtectedStressEightSlot
