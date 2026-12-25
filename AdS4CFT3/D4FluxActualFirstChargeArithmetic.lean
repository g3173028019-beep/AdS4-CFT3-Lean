import AdS4CFT3.D4FluxActualDegreeOneChargeLabels

/-! # Exact finite arithmetic for the first charged curl layer

Reduce the actual degree-one null tensor labels to a sigma of
eight coordinate indices and a fixed-weight exterior label.
The only exterior counts required for the first |q|=3 layer
are middle-grade weights ±2,±4 and degree-five weights ±3.
Their integer Hodge diagonal sums are −4,+1 respectively
in middle grade. These are tiny finite exterior-cardinality
and integer-diagonal calculations of the true Hodge matrix;
they do not evaluate a larger SO(8) branching table. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFirstChargeArithmetic
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualNullCoframeTransform (weight positive)
open D4FluxActualNullFormBasisCharge (exteriorWeight)
open D4FluxActualDegreeOneChargeLabels (ConstantLabel LinearLabel)
open D4FluxActualNullHodgeDiagonalFormula (diagonalInt)
set_option maxRecDepth 4000
def linearSplit (p:ℕ) (q:ℤ):LinearLabel p q≃(Σi:Axis,ConstantLabel p (q-weight i)) where
  toFun s:=⟨s.1.1,⟨s.1.2,by have H:=s.2;omega⟩⟩
  invFun s:=⟨(s.1,s.2.1),by
    change weight s.1+exteriorWeight s.2.1.1=q
    have H:=s.2.2;omega⟩
  left_inv s:=Subtype.ext rfl
  right_inv s:=by cases s;rfl
theorem linear_card_sum (p:ℕ) (q:ℤ):
    Fintype.card (LinearLabel p q)=∑i:Axis,Fintype.card (ConstantLabel p (q-weight i)):=by
  rw [Fintype.card_congr (linearSplit p q),Fintype.card_sigma]
def constantTrace (q:ℤ):ℤ:=∑s:ConstantLabel 4 q,diagonalInt s.1.1
theorem linear_trace_sum (q:ℤ):
    (∑i:LinearLabel 4 q,diagonalInt i.1.2.1)=∑i:Axis,constantTrace (q-weight i):=by
  calc
    _=∑i:Σa:Axis,ConstantLabel 4 (q-weight a),diagonalInt i.2.1.1:=
      Fintype.sum_equiv (linearSplit 4 q) _ _ (fun _=>rfl)
    _=_:=by rw [Fintype.sum_sigma];rfl

/-- The exact concrete eight-axis Finset enumerator avoids the
non-reducible choice of a universe in Set.powersetCard's Fintype instance. -/
def constantFinset (p:ℕ) (q:ℤ):Finset S:=
  ((Finset.univ:Finset Axis).powersetCard p).filter (fun s=>exteriorWeight s=q)
theorem constantFinset_mem (p:ℕ) (q:ℤ) (s:S):
    s∈constantFinset p q↔s.card=p∧exteriorWeight s=q:=by
  simp [constantFinset,Finset.mem_powersetCard]
def constantConcrete (p:ℕ) (q:ℤ):ConstantLabel p q≃(↑(constantFinset p q):Type) where
  toFun s:=⟨s.1.1,(constantFinset_mem _ _ _).mpr ⟨s.1.2,s.2⟩⟩
  invFun s:=⟨⟨s.1,((constantFinset_mem _ _ _).mp s.2).1⟩,((constantFinset_mem _ _ _).mp s.2).2⟩
  left_inv s:=Subtype.ext (Subtype.ext rfl)
  right_inv s:=Subtype.ext rfl
theorem constantConcrete_card (p:ℕ) (q:ℤ):
    Fintype.card (ConstantLabel p q)=(constantFinset p q).card:=by
  rw [Fintype.card_congr (constantConcrete p q),Fintype.card_coe]
theorem constantConcrete_trace (q:ℤ):constantTrace q=∑s∈constantFinset 4 q,diagonalInt s:=by
  unfold constantTrace
  calc
    _=∑s:↑(constantFinset 4 q),diagonalInt s.1:=Fintype.sum_equiv (constantConcrete 4 q) _ _ (fun _=>rfl)
    _=_:=by rw [←Finset.attach_eq_univ];exact Finset.sum_attach _ _
theorem middle_card_q2:Fintype.card (ConstantLabel 4 2)=16:=by rw [constantConcrete_card];decide
theorem middle_card_qneg2:Fintype.card (ConstantLabel 4 (-2))=16:=by rw [constantConcrete_card];decide
theorem middle_card_q4:Fintype.card (ConstantLabel 4 4)=1:=by rw [constantConcrete_card];decide
theorem middle_card_qneg4:Fintype.card (ConstantLabel 4 (-4))=1:=by rw [constantConcrete_card];decide
theorem five_card_q3:Fintype.card (ConstantLabel 5 3)=4:=by rw [constantConcrete_card];decide
theorem five_card_qneg3:Fintype.card (ConstantLabel 5 (-3))=4:=by rw [constantConcrete_card];decide
theorem middle_trace_q2:constantTrace 2= -4:=by rw [constantConcrete_trace];decide
theorem middle_trace_qneg2:constantTrace (-2)= -4:=by rw [constantConcrete_trace];decide
theorem middle_trace_q4:constantTrace 4=1:=by rw [constantConcrete_trace];decide
theorem middle_trace_qneg4:constantTrace (-4)=1:=by rw [constantConcrete_trace];decide

/-- Four coordinates of each Hopf sign are independently
present. Their complete finite sum has the exact two terms. -/
theorem axis_sum {E:Type*} [AddCommMonoid E] (F:ℤ→E):
    ∑i:Axis,F (weight i)=4 • F 1+4 • F (-1):=by
  simp [Fin.sum_univ_succ,weight,positive,Fin.ofNat]
  abel
theorem first_card_q3:Fintype.card (LinearLabel 4 3)=68:=by
  rw [linear_card_sum]
  rw [axis_sum (fun q=>Fintype.card (ConstantLabel 4 (3-q)))]
  norm_num [middle_card_q2,middle_card_q4]
theorem first_card_qneg3:Fintype.card (LinearLabel 4 (-3))=68:=by
  rw [linear_card_sum]
  rw [axis_sum (fun q=>Fintype.card (ConstantLabel 4 (-3-q)))]
  norm_num [middle_card_qneg2,middle_card_qneg4]
theorem first_trace_q3:(∑i:LinearLabel 4 3,diagonalInt i.1.2.1)= -12:=by
  rw [linear_trace_sum,axis_sum (fun q=>constantTrace (3-q))]
  norm_num [middle_trace_q2,middle_trace_q4]
theorem first_trace_qneg3:(∑i:LinearLabel 4 (-3),diagonalInt i.1.2.1)= -12:=by
  rw [linear_trace_sum,axis_sum (fun q=>constantTrace (-3-q))]
  norm_num [middle_trace_qneg2,middle_trace_qneg4]
end D4FluxActualFirstChargeArithmetic
#print axioms AdS4CFT3.D4FluxActualFirstChargeArithmetic.first_trace_q3
#print axioms AdS4CFT3.D4FluxActualFirstChargeArithmetic.first_trace_qneg3
