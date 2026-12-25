import AdS4CFT3.D4VacuumSevenRotations

/-! # Orthogonal Higgs rotations on the original complex scalar entries

The seven Hermitian components plus the one anti-Hermitian
Goldstone reassemble into the four original unconstrained complex
matrices. This realizes orthogonal rotations as actual changes to
the initial fields and proves invariance of the quartic, without
asserting an exact symmetry of the entire ABJM sextic action. -/
noncomputable section
namespace AdS4CFT3.D4VacuumHiggsCoordinates
open Matrix Complex
open ABJM (ColorMatrix)
open D4VacuumMatterVariation (Field)
open D4VacuumEnhancedCommutators (axis herm anti)
open D4VacuumHiggsQuadratures (imag)
open D4VacuumSevenYangMills (Direction seven part yangMills)
open D4VacuumSevenRotations (Ortho mix)
open D4VacuumFlatDirectionOrders (quartic)
def combine {n : ℕ} (X : Direction→ColorMatrix n) (K : ColorMatrix n) : Field n :=
  Fin.cases (X none+K) (fun a=>X (some (a,false))+I • X (some (a,true)))

theorem recover {n : ℕ} (Z : Field n) : combine (seven Z) (anti (Z 0))=Z := by
  funext i;refine Fin.cases ?_ (fun a=>?_) i
  · change herm (Z 0)+(Z 0-herm (Z 0))=Z 0;abel
  · exact (D4VacuumHiggsQuadratures.reconstruct (Z a.succ)).symm

theorem herm_mixed {n : ℕ} {A K : ColorMatrix n} (h:star A=A) (k:star K= -K) :
    herm (A+K)=A := by
  simp only [herm,star_add,h,k,smul_add,smul_neg];module

theorem complex_parts {n : ℕ} {A B : ColorMatrix n} (a:star A=A) (b:star B=B) :
    herm (A+I • B)=A ∧ imag (A+I • B)=B := by
  have s:star (I • B)= -(I • B):=by simp [star_smul,b]
  refine ⟨herm_mixed a s,?_⟩
  simp only [imag,star_add,a,s,smul_sub,smul_add,smul_neg,smul_smul]
  have c:(-I/2)*I=(1/2:ℂ):=by rw [div_mul_eq_mul_div,neg_mul,I_mul_I,neg_neg]
  rw [c];module

theorem inverse {n : ℕ} {X : Direction→ColorMatrix n} (H : ∀ i,star (X i)=X i)
    {K : ColorMatrix n} (k : star K= -K) :
    seven (combine X K)=X ∧ anti (combine X K 0)=K := by
  constructor
  · funext i;cases i with
    | none=>exact herm_mixed (H none) k
    | some p=>
      obtain ⟨a,b⟩:=p
      have E:=complex_parts (H (some (a,false))) (H (some (a,true)))
      cases b
      · exact E.1
      · exact E.2
  · change X none+K-herm (X none+K)=K
    rw [herm_mixed (H none) k];abel

def rotate {n : ℕ} (R : Direction→Direction→ℝ) (Z : Field n) :=
  combine (mix R (seven Z)) (anti (Z 0))

theorem rotated_components {n : ℕ} (R : Direction→Direction→ℝ) (Z : Field n) :
    seven (rotate R Z)=mix R (seven Z) ∧ anti (rotate R Z 0)=anti (Z 0) :=
  inverse (D4VacuumSevenRotations.hermitian_mix R (D4VacuumSevenYangMills.hermitian Z))
    (D4VacuumEnhancedCommutators.skew_anti _)

theorem invariance {n : ℕ} {R : Direction→Direction→ℝ} (h : Ortho R) (Z : Field n) :
    quartic (axis n) (rotate R Z)=quartic (axis n) Z := by
  rw [D4VacuumSevenYangMills.full_quartic,D4VacuumSevenYangMills.full_quartic Z,
    (rotated_components R Z).1,D4VacuumSevenRotations.orthogonal_yangMills h]

theorem rotates_velocity_cone {n : ℕ} {R : Direction→Direction→ℝ} (h : Ortho R) (Z : Field n) :
    D4VacuumTangentCone.IsVelocity (axis n) (rotate R Z) ↔ D4VacuumTangentCone.IsVelocity (axis n) Z := by
  rw [← D4VacuumEnhancedVelocity.quartic_iff_curve,← D4VacuumEnhancedVelocity.quartic_iff_curve,invariance h]

theorem goldstone_blind {n : ℕ} {X : Direction→ColorMatrix n} (H : ∀ i,star (X i)=X i)
    {K L : ColorMatrix n} (k : star K= -K) (l : star L= -L) :
    quartic (axis n) (combine X K)=quartic (axis n) (combine X L) := by
  rw [D4VacuumSevenYangMills.full_quartic,D4VacuumSevenYangMills.full_quartic (combine X L),
    (inverse H k).1,(inverse H l).1]

end AdS4CFT3.D4VacuumHiggsCoordinates
#print axioms AdS4CFT3.D4VacuumHiggsCoordinates.invariance
