import AdS4CFT3.D4FluxActualTensorWeylConstruction

/-! # Explicit Ricci splitting of eight-dimensional algebraic curvature

For an algebraic pair-antisymmetric, pair-symmetric tensor
satisfying the first Bianchi identity, its Ricci contraction
is symmetric. The Kulkarni-Nomizu tensor of the Euclidean
metric with a symmetric matrix U has Ricci tensor 6U+tr(U)g.
The concrete inverse U=(S−tr(S)g/14)/6 gives every symmetric
matrix S exactly. Thus the Ricci map on the algebraic
curvature kernel is a split surjection. This is the actual
trace-removal mechanism needed for the degree-two TT angular
rank, not a preassigned Weyl character. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAlgebraicCurvatureRicci
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualTensorWeylConstruction
abbrev Mat:=Axis→Axis→ℂ
def matrixSym (U:Mat):Prop:=∀i j,U i j=U j i
def tr (U:Mat):ℂ:=∑i:Axis,U i i
def delta (i j:Axis):ℂ:=if i=j then 1 else 0
theorem delta_sym (i j:Axis):delta i j=delta j i:=by simp [delta,eq_comm]
theorem delta_diag (i:Axis):delta i i=1:=by simp [delta]
theorem delta_sum (i j:Axis) (U:Mat):
    ∑a:Axis,delta i a*U a j=U i j:=by
  simp [delta,Finset.sum_ite_eq]
theorem delta_sum_second (i j:Axis) (U:Mat):
    ∑a:Axis,delta a j*U i a=U i j:=by
  simp [delta,Finset.sum_ite_eq']
def algebraic (W:Curv):Prop:=antisym₁ W∧antisym₂ W∧pairSym W∧bianchi W

def kulkarni (U:Mat):Curv:=fun i a j b=>delta i j*U a b+delta a b*U i j-
    delta i b*U a j-delta a j*U i b
theorem kulkarni_first (U:Mat):antisym₁ (kulkarni U):=by
  intro i a j b
  unfold kulkarni
  ring
theorem kulkarni_second {U:Mat} (h:matrixSym U):antisym₂ (kulkarni U):=by
  intro i a j b
  unfold kulkarni
  ring
theorem kulkarni_pair {U:Mat} (h:matrixSym U):pairSym (kulkarni U):=by
  intro i a j b
  unfold kulkarni
  rw [delta_sym j i,delta_sym b a,delta_sym j a,delta_sym b i,h b a,h j i,h b i,h j a]
  ring
theorem kulkarni_bianchi {U:Mat} (h:matrixSym U):bianchi (kulkarni U):=by
  intro i a j b
  unfold kulkarni
  rw [delta_sym j b,delta_sym b a,delta_sym b j,delta_sym a j,h a b,h j b,h a j]
  ring
theorem kulkarni_curvature {U:Mat} (h:matrixSym U):algebraic (kulkarni U):=
  ⟨kulkarni_first U,kulkarni_second h,kulkarni_pair h,kulkarni_bianchi h⟩
theorem ricci_symmetric {W:Curv} (h:algebraic W):matrixSym (ricci W):=by
  intro i j
  apply Finset.sum_congr rfl
  intro a _
  exact h.2.2.1 i a j a
theorem kulkarni_ricci (U:Mat) (i j:Axis):ricci (kulkarni U) i j=6*U i j+delta i j*tr U:=by
  simp only [ricci,kulkarni,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,delta_diag,
    one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,tr,delta_sum,delta_sum_second]
  ring
def sectionMatrix (S:Mat):Mat:=fun i j=>(S i j-delta i j*tr S/14)/6
theorem section_sym {S:Mat} (h:matrixSym S):matrixSym (sectionMatrix S):=by
  intro i j
  unfold sectionMatrix
  rw [delta_sym i j,h i j]
theorem section_trace (S:Mat):tr (sectionMatrix S)=tr S/14:=by
  unfold tr
  simp only [sectionMatrix,delta_diag,one_mul]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold tr
  ring
theorem section_ricci (S:Mat) (i j:Axis):ricci (kulkarni (sectionMatrix S)) i j=S i j:=by
  rw [kulkarni_ricci,section_trace]
  unfold sectionMatrix
  ring
theorem ricci_surjective (S:Mat) (h:matrixSym S):∃W:Curv,algebraic W∧ricci W=S:=
  ⟨kulkarni (sectionMatrix S),kulkarni_curvature (section_sym h),funext fun i=>funext fun j=>section_ricci S i j⟩
def subtractRicci (W:Curv):Curv:=W-kulkarni (sectionMatrix (ricci W))
theorem curvature_sub {W V:Curv} (hW:algebraic W) (hV:algebraic V):algebraic (W-V):=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i a j b
    simp only [Pi.sub_apply,hW.1 i a j b,hV.1 i a j b]
    ring
  · intro i a j b
    simp only [Pi.sub_apply,hW.2.1 i a j b,hV.2.1 i a j b]
    ring
  · intro i a j b
    simp only [Pi.sub_apply,hW.2.2.1 i a j b,hV.2.2.1 i a j b]
  · intro i a j b
    simp only [Pi.sub_apply]
    linear_combination hW.2.2.2 i a j b-hV.2.2.2 i a j b
theorem trace_removed {W:Curv} (h:algebraic W):Weyl (subtractRicci W):=by
  have E:=curvature_sub h (kulkarni_curvature (section_sym (ricci_symmetric h)))
  refine ⟨E.1,E.2.1,E.2.2.1,E.2.2.2,?_⟩
  intro i j
  simp only [subtractRicci,ricci,Pi.sub_apply,Finset.sum_sub_distrib]
  change ricci W i j-ricci (kulkarni (sectionMatrix (ricci W))) i j=0
  rw [section_ricci,sub_self]
end D4FluxActualAlgebraicCurvatureRicci
#print axioms AdS4CFT3.D4FluxActualAlgebraicCurvatureRicci.ricci_surjective
