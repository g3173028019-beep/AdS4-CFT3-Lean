import AdS4CFT3.D4FluxActualSingleFlavorFixedSector
import Mathlib.Data.Fin.Tuple.Sort

/-! # Signed finite-rank protected power-sum transitions

An arbitrary positive integer power sum raises a single filled
occupation by d. If it lands on another occupied level, the real
determinant vanishes. Otherwise the unique sorted occupations give
a new nonnegative GNO profile by the existing unfill equivalence,
with precisely the parity sign of the reordering. This is the
finite-N signed border-strip (Murnaghan–Nakayama) action in the
fermion description, proved via actual dressed Schur polynomials.
No quantum disorder-operator OPE or radial wavefunction
multiplication identity is asserted. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSchurSignedPowerTransition
open Matrix MvPolynomial
open D4FluxActualEigenvalueDiagonalFactors (P)
open D4FluxActualDressedAlternantPieri (Profile Polys raise powerSum sum_raise)
open D4FluxActualSchurQuotient
open D4FluxActualAlternatingCoefficientChamber (signC sorted_increasing)
open D4FluxHalfBPSFermiSea
open D4FluxActualSchurFermiDictionary (state)
theorem numerator_row_permute {N:ℕ} (u:Profile N) (p:Equiv.Perm (Fin N)):
    numerator (u∘p)=C (signC p)*numerator u:=by
  have E:Matrix.of (fun i j:Fin N=>(X j:P N)^(u∘p) i)=
      (Matrix.of fun i j:Fin N=>(X j:P N)^u i).submatrix p id:=by
    apply Matrix.ext;intro i j;rfl
  simp only [numerator]
  rw [E,det_permute]
  simp [signC]
theorem quotient_row_permute {N:ℕ} (u:Profile N) (p:Equiv.Perm (Fin N)):
    schur (u∘p)=C (signC p)*schur u:=by
  apply mul_left_cancel₀ (sea_ne N)
  rw [bialternant,numerator_row_permute,←mul_assoc,mul_comm (sea N),mul_assoc,bialternant]
theorem actual_row_permute {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N) (p:Equiv.Perm (Fin N)):
    dressedSchur k a (u∘p)=C (signC p)*dressedSchur k a u:=by
  have H:=congrArg (dress k a) (quotient_row_permute u p)
  simpa [dressedSchur,map_mul,dress] using H
theorem repeated_occupation_zero {N:ℕ} (k:ℕ) (a:Fin 4) (u:Profile N)
    (h:¬Function.Injective u):dressedSchur k a u=0:=by
  simp only [Function.Injective,not_forall] at h
  obtain ⟨i,j,H⟩:=h;push_neg at H
  unfold dressedSchur
  rw [rejected u H.2 H.1,map_zero]
def shifted {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N):Profile N:=
  raise (fill m).val d i
def Valid {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N):Prop:=Function.Injective (shifted m d i)
noncomputable instance {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N):Decidable (Valid m d i):=Classical.propDecidable _
def sortedOccupation {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N) (h:Valid m d i):Occupation N:=
  ⟨shifted m d i ∘ Tuple.sort (shifted m d i),sorted_increasing _ h⟩
def shiftedMagnetic {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N) (h:Valid m d i):GNO N:=
  unfill (sortedOccupation m d i h)
def reorderedSign {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N):ℂ:=
  signC (Tuple.sort (shifted m d i))
theorem shift_fill {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N) (h:Valid m d i):
    fill (shiftedMagnetic m d i h)=sortedOccupation m d i h:=fill_unfill _
theorem valid_shift_identity {N:ℕ} (k:ℕ) (a:Fin 4) (m:GNO N) (d:ℕ) (i:Fin N)
    (h:Valid m d i):dressedSchur k a (shifted m d i)=
      C (reorderedSign m d i)*state k a (shiftedMagnetic m d i h):=by
  unfold state
  rw [shift_fill]
  have E:((sortedOccupation m d i h).val ∘ (Tuple.sort (shifted m d i)).symm)=shifted m d i:=by
    funext j;change shifted m d i (Tuple.sort (shifted m d i) ((Tuple.sort (shifted m d i)).symm j))=_
    simp
  rw [←E,actual_row_permute]
  simp [reorderedSign,signC,Equiv.Perm.sign_symm]
theorem actual_signed_transition {N:ℕ} (k d:ℕ) [NeZero k] (a:Fin 4) (m:GNO N):
    powerSum (N:=N) k a d*state k a m=
      ∑i:Fin N,if h:Valid m d i then
        C (reorderedSign m d i)*state k a (shiftedMagnetic m d i h) else 0:=by
  classical
  rw [state,actual_powerSum_action]
  apply Finset.sum_congr rfl;intro i _
  change dressedSchur k a (shifted m d i)=_
  by_cases h:Valid m d i
  · simp [h,valid_shift_identity]
  · simp [h,repeated_occupation_zero k a _ h]
theorem momentum_shift {N:ℕ} (m:GNO N) (d:ℕ) (i:Fin N) (h:Valid m d i):
    momentum (sortedOccupation m d i h)=momentum (fill m)+d:=by
  unfold momentum sortedOccupation
  change (∑j:Fin N,shifted m d i (Tuple.sort (shifted m d i) j))=_
  rw [Equiv.sum_comp (Tuple.sort (shifted m d i)) (shifted m d i)]
  exact sum_raise _ _ _
theorem exact_charge_shift {N:ℕ} (k:ℕ) (m:GNO N) (d:ℕ) (i:Fin N) (h:Valid m d i):
    RCharge k (shiftedMagnetic m d i h)=RCharge k m+k*d ∧
    delta k (fill (shiftedMagnetic m d i h))=delta k (fill m)+(k:ℚ)*d/2:=by
  have E:=sum_occupied (shiftedMagnetic m d i h)
  rw [shift_fill,momentum_shift,sum_occupied] at E
  have H:boxes (shiftedMagnetic m d i h)=boxes m+d:=by omega
  have Q:RCharge k (shiftedMagnetic m d i h)=RCharge k m+k*d:=by
    simp [RCharge,H,Nat.mul_add]
  refine ⟨Q,?_⟩
  rw [BPS,BPS,Q];push_cast;ring
end AdS4CFT3.D4FluxActualSchurSignedPowerTransition
#print axioms AdS4CFT3.D4FluxActualSchurSignedPowerTransition.actual_signed_transition
#print axioms AdS4CFT3.D4FluxActualSchurSignedPowerTransition.exact_charge_shift
