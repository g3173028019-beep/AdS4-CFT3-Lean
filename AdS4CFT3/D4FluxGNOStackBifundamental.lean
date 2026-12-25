import AdS4CFT3.D4FluxGNOStackStabilizer

/-! # Rectangular monopole-sector letters under the genuine residual groups

An arbitrary full-color matter matrix may have entries between every
pair of GNO stacks. Multiplication by a flux-preserving transformation
on either side restricts to *matrix multiplication* on each rectangular
color space. In particular the diagonal-block determinant carries one
determinant character, not the power of one guessed scalar phase.
No assumption that the original matter field is block diagonal. -/
noncomputable section
namespace AdS4CFT3.D4FluxGNOStackBifundamental
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental)
open D4MixedBlockLayout (Layout Slots join)
open D4FluxGNOStackStabilizer (Groups assembled)
def tile {N:ℕ} (P:Layout N) (c d:Fin P.count) (Y:ColorMatrix N):
    Matrix (Fin (P.rank c)) (Fin (P.rank d)) ℂ:=
  Y.submatrix (fun i=>P.index ⟨c,i⟩) (fun j=>P.index ⟨d,j⟩)
theorem left {N:ℕ} (P:Layout N) (A:Slots P) (Y:ColorMatrix N) (c d:Fin P.count):
    tile P c d (join P A*Y)=A c*tile P c d Y := by
  ext i j
  change (∑k:Fin N,join P A (P.index ⟨c,i⟩) k*Y k (P.index ⟨d,j⟩))=
    ∑k:Fin (P.rank c),A c i k*Y (P.index ⟨c,k⟩) (P.index ⟨d,j⟩)
  rw [←Equiv.sum_comp P.index (fun k=>join P A (P.index ⟨c,i⟩) k*Y k (P.index ⟨d,j⟩)),Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · apply Finset.sum_congr rfl;intro k _;rw [D4MixedBlockLayout.inner]
  · intro t _ ne;apply Finset.sum_eq_zero;intro k _;rw [D4MixedBlockLayout.outer P A (Ne.symm ne),zero_mul]
  · simp
theorem right {N:ℕ} (P:Layout N) (A:Slots P) (Y:ColorMatrix N) (c d:Fin P.count):
    tile P c d (Y*join P A)=tile P c d Y*A d := by
  ext i j
  change (∑k:Fin N,Y (P.index ⟨c,i⟩) k*join P A k (P.index ⟨d,j⟩))=
    ∑k:Fin (P.rank d),Y (P.index ⟨c,i⟩) (P.index ⟨d,k⟩)*A d k j
  rw [←Equiv.sum_comp P.index (fun k=>Y (P.index ⟨c,i⟩) k*join P A k (P.index ⟨d,j⟩)),Fintype.sum_sigma]
  rw [Finset.sum_eq_single d]
  · apply Finset.sum_congr rfl;intro k _;rw [D4MixedBlockLayout.inner]
  · intro t _ ne;apply Finset.sum_eq_zero;intro k _;rw [D4MixedBlockLayout.outer P A ne,mul_zero]
  · simp
theorem transforms {N:ℕ} (P:Layout N) (U V:Groups P) (Y:ColorMatrix N) (c d:Fin P.count):
    tile P c d (bifundamental (assembled P U,assembled P V) Y)=
      (U c).val*tile P c d Y*star (V d).val := by
  let A:Slots P:=fun i=>(U i).val;let B:Slots P:=fun i=>(V i).val
  change tile P c d (join P A*Y*star (join P B))=_
  rw [←D4MixedBlockLayout.adj,right,left];rfl
def character {n:ℕ} (U V:UN n):ℂ:=U.val.det*star V.val.det
theorem det_unit {n:ℕ} (U:UN n):star U.val.det*U.val.det=1 := by
  have q:=congrArg Matrix.det U.property.1
  simpa only [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,Matrix.det_one] using q
theorem det_ne {n:ℕ} (U:UN n):U.val.det≠0 := by
  intro e;have p:=det_unit U;rw [e,mul_zero] at p;exact zero_ne_one p
theorem char_ne {n:ℕ} (U V:UN n):character U V≠0 :=
  mul_ne_zero (det_ne U) (mt star_eq_zero.mp (det_ne V))
theorem weight {N:ℕ} (P:Layout N) (U V:Groups P) (Y:ColorMatrix N) (c:Fin P.count):
    (tile P c c (bifundamental (assembled P U,assembled P V) Y)).det=
      character (U c) (V c)*(tile P c c Y).det := by
  rw [transforms,Matrix.det_mul,Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,character];ring
theorem orbit_loop {N:ℕ} (P:Layout N) (U V:Groups P) (A B:ColorMatrix N) (c d:Fin P.count):
    (tile P c d (bifundamental (assembled P U,assembled P V) A)*
      tile P d c (bifundamental (assembled P V,assembled P U) B)).trace=
    (tile P c d A*tile P d c B).trace := by
  rw [transforms,transforms]
  have q:star (V d).val*(V d).val=1:=(V d).property.1
  have s:star (U c).val*(U c).val=1:=(U c).property.1
  calc
    _=((U c).val*(tile P c d A*(star (V d).val*(V d).val)*tile P d c B)*star (U c).val).trace:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [q,Matrix.mul_one,Matrix.trace_mul_cycle,s,Matrix.one_mul]
end AdS4CFT3.D4FluxGNOStackBifundamental
#print axioms AdS4CFT3.D4FluxGNOStackBifundamental.weight
#print axioms AdS4CFT3.D4FluxGNOStackBifundamental.orbit_loop
