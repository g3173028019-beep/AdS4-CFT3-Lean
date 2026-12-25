import AdS4CFT3.TwistedCollectiveCompliance
import AdS4CFT3.TwistedFlavorAngularBound
/-!
# The actual collective radial response in the flavor-split Bethe problem

A rigid shift of all radial coordinates has no pairwise radial action.
It is lifted precisely through the Chern–Simons level and the angular
response.  Consequently an extreme angular pole on a *different* site
does not force the collective mode to be exponentially soft. The lower
bound below only needs one bulk site. This is a Rayleigh stiffness; it
is not the smallest eigenvalue and is not the entire radial determinant.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic
open AdS4CFT3.Twisted.CollectiveCompliance
open scoped Matrix

/-- One unit of radial translation at every Cartan site. -/
def collectiveRadial (N : ℕ) : Fin N → ℝ := 1

theorem radial_translation_null {N : ℕ} (G : Fin N → Fin N → ℂ) :
    radialBlock G *ᵥ collectiveRadial N = 0 := by
  ext i
  rw [radialBlock, Matrix.sub_mulVec]
  simp [Matrix.mulVec, dotProduct, collectiveRadial, Matrix.diagonal_apply, rowTotals]

/-- Antisymmetry of the real scattering coefficients cancels exactly in
the transposed mixed block; no analogous claim on its row sums is needed. -/
theorem mixed_translation_left {N : ℕ} (k : ℝ) (G : Fin N → Fin N → ℂ)
    (H : ∀ i j, star (G i j) = -G j i) :
    (mixedBlock k G).transpose *ᵥ collectiveRadial N = k • collectiveRadial N := by
  have skew := (anti_conj_parts G H).1
  ext i
  rw [Matrix.mulVec_transpose]
  simp only [mixedBlock, Matrix.vecMul_sub, Matrix.vecMul_smul,
    Matrix.vecMul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.vecMul_diagonal]
  have col : (collectiveRadial N ᵥ* pairRe G) i = -rowTotals (pairRe G) i := by
    change (∑ j, (1:ℝ) * pairRe G j i) = -∑ j,pairRe G i j
    simp only [one_mul, skew i, sum_neg_distrib]
  rw [col]
  simp [collectiveRadial]

theorem schur_energy_response {N : ℕ} (k : ℝ) (G : Fin N → Fin N → ℂ)
    (x : Fin N → ℝ) :
    x ⬝ᵥ (radialSchur k G *ᵥ x) =
      x ⬝ᵥ (radialBlock G *ᵥ x) +
      compliance (angularBlock G) ((mixedBlock k G).transpose *ᵥ x) := by
  rw [radialSchur, Matrix.add_mulVec, dotProduct_add, ←Matrix.mulVec_mulVec,
    ←Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x (mixedBlock k G)]
  simp only [compliance,Matrix.mulVec_transpose]

theorem collective_radial_stiffness {N : ℕ} (k : ℝ) (G : Fin N → Fin N → ℂ)
    (H : ∀ i j, star (G i j) = -G j i) :
    collectiveRadial N ⬝ᵥ (radialSchur k G *ᵥ collectiveRadial N) =
      k^2 * compliance (angularBlock G) 1 := by
  rw [schur_energy_response, radial_translation_null, dotProduct_zero,
    zero_add, mixed_translation_left k G H]
  simp only [compliance, collectiveRadial, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

theorem angular_diagonal_energy_lower {N : ℕ} (G : Fin N → Fin N → ℂ)
    (H : ∀ i j, star (G i j) = -G j i) (Y : ∀ i j, 0 < pairDiss G i j)
    (x : Fin N → ℝ) :
    ∑ i, selfWeight G i * x i^2 ≤ x ⬝ᵥ (angularBlock G *ᵥ x) := by
  rw [angular_split, Matrix.add_mulVec, dotProduct_add]
  have more : 0 ≤ x ⬝ᵥ (angularOff G *ᵥ x) := by
    simpa using (angular_off_pos G H Y).dotProduct_mulVec_nonneg x
  calc
    _ = x ⬝ᵥ (Matrix.diagonal (selfWeight G) *ᵥ x) := by
      unfold dotProduct
      simp only [Matrix.mulVec_diagonal]
      exact sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := le_add_of_nonneg_right more

theorem collective_radial_upper {N : ℕ} (k : ℝ) (G : Fin N → Fin N → ℂ)
    (H : ∀ i j, star (G i j) = -G j i) (Y : ∀ i j, 0 < pairDiss G i j) :
    collectiveRadial N ⬝ᵥ (radialSchur k G *ᵥ collectiveRadial N) ≤
      k^2 * ∑ i, (selfWeight G i)⁻¹ := by
  rw [collective_radial_stiffness k G H]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact uniform_upper (angular_posDef G H Y) (selfWeight G)
    (fun i => mul_pos (by norm_num) (Y i i)) (angular_diagonal_energy_lower G H Y)

theorem collective_radial_site_lower {N : ℕ} (k : ℝ) (G : Fin N → Fin N → ℂ)
    (H : ∀ i j, star (G i j) = -G j i) (Y : ∀ i j, 0 < pairDiss G i j)
    (i : Fin N) :
    k^2 ≤ angularBlock G i i *
      (collectiveRadial N ⬝ᵥ (radialSchur k G *ᵥ collectiveRadial N)) := by
  have u := single_site_lower (angular_posDef G H Y) (1 : Fin N → ℝ) i
  simp only [Pi.one_apply, one_pow] at u
  rw [collective_radial_stiffness k G H]
  nlinarith only [mul_le_mul_of_nonneg_left u (sq_nonneg k)]

/-- For a bulk site with fixed self-stiffness the genuine row comparison
turns the previous bound into an inverse-polynomial lower bound. -/
theorem collective_radial_row_lower {N : ℕ} (k : ℝ) (G : Fin N → Fin N → ℂ)
    (H : ∀ i j, star (G i j) = -G j i) (Y : ∀ i j, 0 < pairDiss G i j)
    (C : ℝ) (R : ∀ i j, pairDiss G i j ≤ C * pairDiss G i i) (i : Fin N) :
    k^2 ≤ ((N:ℝ)*C+1) * pairDiss G i i *
      (collectiveRadial N ⬝ᵥ (radialSchur k G *ᵥ collectiveRadial N)) := by
  have lo := collective_radial_site_lower k G H Y i
  have b : angularBlock G i i ≤ ((N:ℝ)*C + 1) * pairDiss G i i := by
    have row := sum_le_sum (s:=univ) (fun j _ => R i j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at row
    simp [angularBlock, Matrix.add_apply, rowTotals]
    linarith
  have z : 0 ≤ compliance (angularBlock G) (1 : Fin N → ℝ) := by
    simpa [compliance] using
      (angular_posDef G H Y).inv.posSemidef.dotProduct_mulVec_nonneg (1 : Fin N → ℝ)
  have pos : 0 ≤ collectiveRadial N ⬝ᵥ (radialSchur k G *ᵥ collectiveRadial N) := by
    rw [collective_radial_stiffness k G H]
    positivity
  exact lo.trans (mul_le_mul_of_nonneg_right b pos)

theorem genuine_pair_symmetry {N : ℕ} {p : Region} {t η : ℝ}
    {w : Point N} (S : State p t η w) (i j : Fin N) :
    star (coeff p (dif w i j)) = -coeff p (dif w j i) := by
  have F : dif w j i = Chamber.flip (dif w i j) := by
    calc dif w j i = dif (reflect w) j i := congrArg (fun u => dif u j i) (reflection S)
         _ = _ := dif_reflect w j i
  change starRingEnd ℂ (coeff p (dif w i j)) = _
  have e := coeffFlip p (dif w i j)
  rw [←F] at e
  rw [e, neg_neg]

theorem genuine_collective_bounds {N : ℕ} {p : Region} {t η : ℝ} {w : Point N}
    (k : ℝ) (ha : 0 < p.α) (hb : 0 < p.β) (S : State p t η w) (i : Fin N) :
    let G := fun i j => coeff p (dif w i j)
    let E := collectiveRadial N ⬝ᵥ (radialSchur k G *ᵥ collectiveRadial N)
    k^2 ≤ ((N:ℝ)*(3/(cosFloor p)^2)+1) * pairDiss G i i * E ∧
    E ≤ k^2 * ∑ j, (selfWeight G j)⁻¹ := by
  dsimp only
  let G := fun i j => coeff p (dif w i j)
  have H := genuine_pair_symmetry S
  have Y (i j : Fin N) : 0 < pairDiss G i j := dissipative (S.1 i j)
  exact ⟨collective_radial_row_lower k G H Y _ (genuine_row_bound ha hb S) i,
    collective_radial_upper k G H Y⟩

#print axioms collective_radial_stiffness
#print axioms genuine_collective_bounds
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
