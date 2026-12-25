import AdS4CFT3.D4FluxActualSchurFermiDictionary
import Mathlib.Data.Finset.Powerset

/-! # Actual elementary symmetric insertion: finite-N vertical-strip Pieri

An elementary symmetric polynomial of degree r in the true dressed
variables raises r *different* occupied levels by one. Permuting the
chosen Cartesian columns to determinant rows is an exact bijection
of r-element subsets; hence the coefficients of all admitted
transitions are exactly one. Equal raised rows vanish before
normalization. A global polynomial cancellation then yields the
actual Schur and GNO physical representative Pieri rule. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurElementaryPieri
open Matrix MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys Profile alt w)
open D4FluxActualSchurQuotient (dressedSchur actual_bialternant actual_sea_ne)
open D4FluxHalfBPSFermiSea
open D4FluxActualSchurFermiDictionary (state)
def elementary {N:ℕ} (k r:ℕ) (a:Fin 4):Polys N:=
  ∑S∈(Finset.univ:Finset (Fin N)).powersetCard r,∏j∈S,w k a j
def raiseSet {N:ℕ} (u:Profile N) (S:Finset (Fin N)):Profile N:=
  fun i=>u i+if i∈S then 1 else 0
theorem chosen_product {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N)
    (p:Equiv.Perm (Fin N)) (S:Finset (Fin N)):
    (∏l:Fin N,w k a l^raiseSet u (S.map p.toEmbedding) (p l))=
    (∏l:Fin N,w k a l^u (p l))*(∏l∈S,w k a l):=by
  classical
  simp only [raiseSet,pow_add,Finset.prod_mul_distrib]
  congr 1
  have E (l:Fin N):p l∈S.map p.toEmbedding ↔ l∈S:=by rw [Finset.mem_map_equiv,p.symm_apply_apply]
  simp_rw [E,pow_ite,pow_one,pow_zero]
  exact Finset.prod_ite_mem_eq _ _
theorem subset_reindex {N r:ℕ} {R:Type*} [AddCommMonoid R]
    (p:Equiv.Perm (Fin N)) (f:Finset (Fin N)→R):
    (∑S∈(Finset.univ:Finset (Fin N)).powersetCard r,f (S.map p.toEmbedding))=
      ∑S∈(Finset.univ:Finset (Fin N)).powersetCard r,f S:=by
  change (∑S∈(Finset.univ:Finset (Fin N)).powersetCard r,f ((Finset.mapEmbedding p.toEmbedding).toEmbedding S))=_
  rw [←Finset.sum_map]
  change (∑S∈((Finset.univ:Finset (Fin N)).powersetCard r).map (Finset.mapEmbedding p.toEmbedding).toEmbedding,f S)=_
  rw [←Finset.powersetCard_map,Finset.map_univ_equiv]
theorem elementary_action {N:ℕ} (k r:ℕ) (a:Fin 4) (u:Profile N):
    elementary (N:=N) k r a*alt k a u=
      ∑S∈(Finset.univ:Finset (Fin N)).powersetCard r,alt k a (raiseSet u S):=by
  classical
  unfold elementary alt
  simp only [Matrix.det_apply',Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
  calc
    _=∑p:Equiv.Perm (Fin N),∑S∈(Finset.univ:Finset (Fin N)).powersetCard r,
      (↑↑(Equiv.Perm.sign p):Polys N)*(∏l:Fin N,w k a l^raiseSet u (S.map p.toEmbedding) (p l)):=by
      apply Finset.sum_congr rfl;intro p _
      apply Finset.sum_congr rfl;intro S _
      rw [chosen_product];ring
    _=∑p:Equiv.Perm (Fin N),∑S∈(Finset.univ:Finset (Fin N)).powersetCard r,
      (↑↑(Equiv.Perm.sign p):Polys N)*(∏l:Fin N,w k a l^raiseSet u S (p l)):=by
      apply Finset.sum_congr rfl;intro p _
      exact subset_reindex p (fun S=>(↑↑(Equiv.Perm.sign p):Polys N)*(∏l:Fin N,w k a l^raiseSet u S (p l)))
    _=_:=Finset.sum_comm
theorem raised_monotone {N:ℕ} {u:Profile N} (hu:StrictMono u) (S:Finset (Fin N)):
    Monotone (raiseSet u S):=by
  intro i j h
  rcases eq_or_lt_of_le h with e|e
  · rw [e]
  · have H:=hu e
    simp only [raiseSet];split_ifs <;> omega
theorem rejected_set {N:ℕ} (k:ℕ) (a:Fin 4) {u:Profile N}
    (hu:StrictMono u) (S:Finset (Fin N)) (h:¬StrictMono (raiseSet u S)):
    alt k a (raiseSet u S)=0:=by
  by_contra nz
  apply h;intro i j ij
  apply lt_of_le_of_ne (raised_monotone hu S ij.le)
  intro E
  exact nz (D4FluxActualDressedAlternantPieri.repeated_zero _ _ _ ij.ne E)
theorem vertical_pieri {N:ℕ} (k r:ℕ) [NeZero k] (a:Fin 4)
    {u:Profile N} (hu:StrictMono u):
    elementary (N:=N) k r a*dressedSchur k a u=
      ∑S∈((Finset.univ:Finset (Fin N)).powersetCard r).filter (fun S=>StrictMono (raiseSet u S)),
        dressedSchur k a (raiseSet u S):=by
  classical
  apply mul_left_cancel₀ (actual_sea_ne k a)
  rw [←mul_assoc,mul_comm (alt k a _),mul_assoc,actual_bialternant,Finset.mul_sum]
  simp_rw [actual_bialternant]
  rw [elementary_action,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro S _
  by_cases H:StrictMono (raiseSet u S)
  · simp [H]
  · simp [H,rejected_set k a hu S H]
def admissible {N:ℕ} (m:GNO N) (S:Finset (Fin N)):Prop:=Monotone (raiseSet m.val S)
theorem fill_raise_set {N:ℕ} (m:GNO N) (S:Finset (Fin N)) (l:Fin N):
    raiseSet (fill m).val S l=raiseSet m.val S l+l.val:=by
  simp [raiseSet,fill];omega
def addVertical {N:ℕ} (m:GNO N) (S:Finset (Fin N)) (h:admissible m S):GNO N:=
  ⟨raiseSet m.val S,h⟩
theorem actual_filled_vertical {N:ℕ} (m:GNO N) (S:Finset (Fin N)) (h:admissible m S):
    (fill (addVertical m S h)).val=raiseSet (fill m).val S:=by
  funext l;exact (fill_raise_set m S l).symm
theorem admissible_iff {N:ℕ} (m:GNO N) (S:Finset (Fin N)):
    admissible m S ↔ StrictMono (raiseSet (fill m).val S):=by
  constructor
  · intro H;rw [←actual_filled_vertical m S H];exact (fill _).property
  · intro H
    have E:(unfill ⟨raiseSet (fill m).val S,H⟩).val=raiseSet m.val S:=by
      funext i
      change raiseSet (fill m).val S i-i.val=_
      rw [fill_raise_set,Nat.add_sub_cancel]
    rw [admissible,←E];exact (unfill ⟨raiseSet (fill m).val S,H⟩).property
theorem vertical_charge {N:ℕ} (k:ℕ) (m:GNO N) (S:Finset (Fin N)) (h:admissible m S):
    RCharge k (addVertical m S h)=RCharge k m+k*S.card ∧
    delta k (fill (addVertical m S h))=delta k (fill m)+(k:ℚ)*S.card/2:=by
  have B:boxes (addVertical m S h)=boxes m+S.card:=by
    simp [boxes,addVertical,raiseSet,Finset.sum_add_distrib,Finset.sum_ite_mem_eq]
  have E:RCharge k (addVertical m S h)=RCharge k m+k*S.card:=by simp [RCharge,B,Nat.mul_add]
  refine ⟨E,?_⟩
  rw [BPS,BPS,E];push_cast;ring
end AdS4CFT3.D4FluxActualSchurElementaryPieri
#print axioms AdS4CFT3.D4FluxActualSchurElementaryPieri.vertical_pieri
#print axioms AdS4CFT3.D4FluxActualSchurElementaryPieri.vertical_charge
