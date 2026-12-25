import AdS4CFT3.MellinOddKKThirdEdgeShape
import AdS4CFT3.MellinMixedKKPositiveEdgeData
/-!
# Finite-shell calibration from the first three actual edge entries

The two known neighboring weights are normalized relative to the maximal
charge in the same shell. Turning H₁,H₂ into Taylor jets requires
dividing the second difference by 2!; this convention matters when a
finite-shell stencil is used as an estimator of a physical x-density.
Both finite-shell corrections have definite positive signs.
-/
namespace AdS4CFT3.MellinOddKKEdgeCalibratedJets
open Real
open MellinOddKKThirdEdgeShape (H1 H2)
open MellinMixedKKInwardJets (jet)
noncomputable section

/-- The first and second inward Taylor coefficients, inferred from the
archival three neighboring charge rows. The physical shell has m≥2. -/
def first (m:ℕ):ℚ:=((m:ℚ)+2)*(H1 m-1)
def second (m:ℕ):ℚ:=((m:ℚ)+2)^2*(H2 m-2*H1 m+1)/2

def δ₁ (m:ℕ):ℝ:=2/(3*(2*(m:ℝ)+3))
def δ₂ (m:ℕ):ℝ:=(104*(m:ℝ)^2+318*m+241)/(15*(2*m+1)*(2*m+3)^2)

theorem first_shift (m:ℕ):(first m:ℝ)=2/3+δ₁ m := by
  unfold first H1 δ₁
  push_cast
  field_simp (disch:=positivity);ring

theorem second_shift (m:ℕ):(second m:ℝ)=7/15+δ₂ m := by
  unfold second H2 H1 δ₂
  push_cast
  field_simp (disch:=positivity);ring

theorem δ₁_pos (m:ℕ):0<δ₁ m:=by unfold δ₁;positivity
theorem δ₂_pos (m:ℕ):0<δ₂ m:=by unfold δ₂;positivity

/-- Only the first three measured values enter an order-three estimator.
The arbitrary zero extension is not a statement about the high jets. -/
def calibrated (m:ℕ):ℕ→ℝ
  | 0=>1
  | 1=>first m
  | 2=>second m
  | _=>0

theorem physical_three (m:ℕ) :
    calibrated m 0=jet 0 ∧ calibrated m 1=jet 1+δ₁ m ∧ calibrated m 2=jet 2+δ₂ m := by
  obtain ⟨u,v,w,_,_,_⟩:=MellinMixedKKInwardJets.first_six
  exact ⟨u.symm,(first_shift m).trans (by rw [v]),(second_shift m).trans (by rw [w])⟩

/-- Sharp enough to certify a sub-one-percent bin bound for m≥13.
The choice of 13 is an analytic polynomial sign check, not a scan through
shell data. The 1/56 and 1/252 are beta weights after restoring x^6. -/
theorem budget {m:ℕ} (hm:13≤m):δ₁ m/56+δ₂ m/252≤1/1470 := by
  have h:(13:ℝ)≤m:=by exact_mod_cast hm
  obtain ⟨u,hu,eq⟩:∃u:ℝ,0≤u ∧ (m:ℝ)=u+13:=⟨(m:ℝ)-13,by linarith,by ring⟩
  unfold δ₁ δ₂
  rw [eq]
  field_simp (disch:=positivity)
  nlinarith [sq_nonneg u,pow_nonneg hu 3]

#print axioms physical_three
#print axioms budget
end
end AdS4CFT3.MellinOddKKEdgeCalibratedJets
