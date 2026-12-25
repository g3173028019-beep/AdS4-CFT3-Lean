import AdS4CFT3.D4VacuumGaugeResolvedResponse
import AdS4CFT3.D4VacuumSeparatingFlavorSmear

/-! # Finite-color off-diagonal mass tomography without gauge-dependent sources

At *every* separated rank-N vacuum a single choice of flavor calibration
works for all squared 2Υ composites and all subsequent perturbations.
The quadratic responses recover each individual gauge-horizontal norm,
including on equal-radius backgrounds. They are invariant in an arbitrary
biunitary frame, and summing them recovers the microscopic scalar Hessian.
The chosen eigenvalues label colors by their background matter data; they are
not fixed color matrix units, and no independent choice of gauge for each
perturbation or each edge is made. -/
noncomputable section
namespace AdS4CFT3.D4VacuumMassTomography
open ABJM (UN normalizedPotential)
open D4CollectiveHiggsGram (gap)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumMatterVariation (Field)
open D4VacuumSpectralColorTags (Smear level)
open D4VacuumColorBlocks (diagonalField block)
open D4VacuumGaugeResolvedResponse (readout)
open D4VacuumFinitePotential (oneSide blockValue)
open D4VacuumBiunitaryHessian (transform)
open D4VacuumMatterDiscriminant (lengthSq)
open D4VacuumHorizontalSplit (rest)
def oriented {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) (Y Z:Field n) :=
  deriv (deriv (fun t:ℝ=>readout s w i j (Y+t • Z))) 0
def response {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n) (Y Z:Field n) :=
  oriented s w i j Y Z+oriented s w j i Y Z

theorem frame {n : ℕ} (s:Smear) (w:Fin n→ℂ) (i j:Fin n)
    (p:UN n×UN n) (Y Z:Field n) :
    oriented s w i j (transform p Y) Z=oriented s w i j Y (transform p⁻¹ Z) := by
  have e:(fun t:ℝ=>readout s w i j (transform p Y+t • Z))=
      (fun t:ℝ=>readout s w i j (Y+t • transform p⁻¹ Z)):=by
    funext t
    have f:=D4VacuumGaugeResolvedResponse.invariant s w i j p (Y+t • transform p⁻¹ Z)
    rw [D4VacuumEdgeTorus.transform_line,D4VacuumBiunitaryHessian.transportBack] at f
    exact f
  unfold oriented;rw [e]

theorem any_frame {n : ℕ} (s:Smear) (v:Fin n→V)
    (inj:Function.Injective (fun a=>level s (v a))) (p:UN n×UN n) (Z:Field n) (i j:Fin n) :
    response s (fun a=>level s (v a)) i j (transform p (diagonalField v)) Z=
      2*blockValue (v i) (v j) (block (transform p⁻¹ Z) i j) := by
  simp only [response,frame];apply D4VacuumGaugeResolvedResponse.pair_response s v inj

/-- No extra separation hypothesis on some privileged flavor coordinate:
existence of a single good smearing follows from the actual Gram-matrix criterion. -/
theorem calibrate {n : ℕ} (v:Fin n→V) (sep:∀i j,i≠j→gap (v i) (v j)≠0) :
    ∃s:Smear,Function.Injective (fun a=>level s (v a)) ∧
      ∀ (p:UN n×UN n) (Z:Field n) (i j:Fin n),i≠j →
        response s (fun a=>level s (v a)) i j (transform p (diagonalField v)) Z=
          12*gap (v i) (v j)*lengthSq (rest (v i) (v j) (block (transform p⁻¹ Z) i j)) := by
  obtain ⟨s,inj⟩:=D4VacuumSeparatingFlavorSmear.separate v sep
  refine ⟨s,inj,?_⟩;intro p Z i j ne
  rw [any_frame s v inj,blockValue,if_neg (sep i j ne)];ring

/-- The individually resolved readings sum back to the actual diagonal-frame
microscopic Hessian, with each unordered color pair counted only once. -/
theorem no_missing_weight {n : ℕ} (s:Smear) (v:Fin n→V)
    (inj:Function.Injective (fun a=>level s (v a))) (Z:Field n) :
    (∑i,∑j,if i<j then response s (fun a=>level s (v a)) i j (diagonalField v) Z else 0)=
      deriv (deriv (D4VacuumActualHessian.path (diagonalField v) Z)) 0 := by
  rw [D4VacuumActualHessian.diagonal_hessian,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
  by_cases e:i<j
  · simp only [if_pos e,response,oriented];apply D4VacuumGaugeResolvedResponse.pair_response s v inj
  · simp [e]

end AdS4CFT3.D4VacuumMassTomography
#print axioms AdS4CFT3.D4VacuumMassTomography.calibrate
#print axioms AdS4CFT3.D4VacuumMassTomography.no_missing_weight
