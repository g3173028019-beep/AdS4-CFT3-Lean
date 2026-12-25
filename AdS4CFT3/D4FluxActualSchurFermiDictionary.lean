import AdS4CFT3.D4FluxActualSchurGrading
import AdS4CFT3.D4FluxActualSchurIndependence
import AdS4CFT3.D4FluxHalfBPSFermiSea

/-! # Actual finite-N half-BPS Schur states and the shifted Fermi sea

For a nonnegative ordered GNO profile, the globally defined
holomorphic dressed Schur polynomial uses its filled-sea shifted
exponents. It has exactly degree kΣm, is Weyl- and residual-phase
invariant, and is nonzero. Raising one allowable Young box in this
basis agrees *literally* with the unfilled magnetic profile under the
existing Fermi-sea equivalence. The protected charge changes by k
and the subtracted BPS excitation energy by k/2.

This is a classical holomorphic representative with the protected
charge dictionary. It does not claim that local quantum disorder
operator multiplication equals polynomial multiplication, nor that
a Laguerre radial wavefunction is itself a Schur polynomial. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurFermiDictionary
open MvPolynomial
open D4FluxHalfBPSFermiSea
open D4FluxActualDressedAlternantPieri (Polys raise powerSum)
open D4FluxActualSchurQuotient (dressedSchur)
open D4FluxActualSchurGrading (actual_degree actual_weyl actual_residual)
def state {N:ℕ} (k:ℕ) (a:Fin 4) (m:GNO N):Polys N:=
  dressedSchur k a (fill m).val
theorem true_charge {N:ℕ} (k:ℕ) (a:Fin 4) (m:GNO N):
    (state k a m).IsHomogeneous (RCharge k m):=by
  have S:=sum_occupied m
  change (∑i,(fill m).val i)=boxes m+staircase N at S
  have E:(∑i:Fin N,i.val)≤∑i,(fill m).val i:=by change staircase N≤_ ;omega
  have H:=actual_degree k a (fill m).val E
  change (dressedSchur k a (fill m).val).IsHomogeneous
    (k*((∑i,(fill m).val i)-staircase N)) at H
  rwa [S,Nat.add_sub_cancel] at H
theorem phase_and_Weyl {N:ℕ} (k:ℕ) (a:Fin 4) (m:GNO N):
    (∀(g:Fin N→ℂ), (∀i,g i^k=1)→∀v:Fin N × Fin 4→ℂ,
      eval (fun ia=>g ia.1*v ia) (state k a m)=eval v (state k a m)) ∧
    (∀(p:Equiv.Perm (Fin N)) (v:Fin N × Fin 4→ℂ),
      eval (fun ia=>v (p ia.1,ia.2)) (state k a m)=eval v (state k a m)) :=
  ⟨fun g hg v=>actual_residual k a (fill m).val g hg v,
   fun p v=>actual_weyl k a (fill m).val p v⟩
theorem state_independent {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4):
    LinearIndependent ℂ (fun m:GNO N=>state k a m):=by
  exact (D4FluxActualSchurIndependence.actual_schur_independent k a).comp
    (states N) (states N).injective
theorem nonzero {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4) (m:GNO N):
    state k a m≠0:=(state_independent k a).ne_zero m
def addable {N:ℕ} (m:GNO N) (i:Fin N):Prop:=
  Monotone (raise m.val 1 i)
noncomputable instance {N:ℕ} (m:GNO N):Fintype {i:Fin N // addable m i}:=Fintype.ofFinite _
def addBox {N:ℕ} (m:GNO N) (i:Fin N) (h:addable m i):GNO N:=
  ⟨raise m.val 1 i,h⟩
theorem raised_fill {N:ℕ} (m:GNO N) (i l:Fin N):
    raise (fill m).val 1 i l=raise m.val 1 i l+l.val:=by
  simp [raise,fill];omega
theorem addable_iff {N:ℕ} (m:GNO N) (i:Fin N):
    addable m i ↔ StrictMono (raise (fill m).val 1 i):=by
  constructor
  · intro h
    have H:(fill (addBox m i h)).val=raise (fill m).val 1 i:=by
      funext l;exact (raised_fill m i l).symm
    rw [←H];exact (fill (addBox m i h)).property
  · intro h
    have H:(unfill ⟨raise (fill m).val 1 i,h⟩).val=raise m.val 1 i:=by
      funext l;change raise (fill m).val 1 i l-l.val=_
      rw [raised_fill,Nat.add_sub_cancel]
    rw [addable,←H];exact (unfill ⟨raise (fill m).val 1 i,h⟩).property
theorem real_transition {N:ℕ} (m:GNO N) (i:Fin N) (h:addable m i):
    (fill (addBox m i h)).val=raise (fill m).val 1 i:=by
  funext l;exact (raised_fill m i l).symm
theorem allowed_boxes {N:ℕ} (m:GNO N) (i:Fin N) (h:addable m i):
    boxes (addBox m i h)=boxes m+1:=
  D4FluxActualDressedAlternantPieri.sum_raise _ _ _
theorem transition_charge_energy {N:ℕ} (k:ℕ) (m:GNO N) (i:Fin N) (h:addable m i):
    RCharge k (addBox m i h)=RCharge k m+k ∧
    delta k (fill (addBox m i h))=delta k (fill m)+(k:ℚ)/2:=by
  have H:RCharge k (addBox m i h)=RCharge k m+k:=by
    simp [RCharge,allowed_boxes,Nat.mul_add]
  refine ⟨H,?_⟩
  rw [BPS,BPS,H];push_cast;ring
/-- No unphysical fifth state arises at a repeated occupation. The sum
    is exactly over magnetic profiles remaining in the closed Weyl chamber. -/
theorem physical_one_box_action {N:ℕ} (k:ℕ) [NeZero k] (a:Fin 4) (m:GNO N):
    powerSum (N:=N) k a 1*state k a m=
      ∑ i:{i:Fin N // addable m i},state k a (addBox m i.val i.property):=by
  classical
  rw [state,D4FluxActualSchurQuotient.actual_oneBox_action k a (fill m).property]
  simp_rw [←addable_iff]
  rw [Finset.sum_subtype (p:=addable m) _ (by simp) (fun i=>dressedSchur k a (raise (fill m).val 1 i))]
  apply Finset.sum_congr rfl;intro i _
  rw [state,real_transition]
end AdS4CFT3.D4FluxActualSchurFermiDictionary
#print axioms AdS4CFT3.D4FluxActualSchurFermiDictionary.true_charge
#print axioms AdS4CFT3.D4FluxActualSchurFermiDictionary.transition_charge_energy
#print axioms AdS4CFT3.D4FluxActualSchurFermiDictionary.physical_one_box_action
