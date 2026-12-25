import AdS4CFT3.Geometry

/-! # Electric Freund--Rubin flux: AdS₄ × S⁷

In an orthonormal frame (z,t,x,y) followed by seven spacelike directions,
we compute both contractions of F = f vol₄ in the eleven-dimensional
trace-reversed Einstein equation. All four-form components and their sums
are constructed, not assigned from the expected stress tensor. The
geometry-side effective Ricci coefficients and input status are explicit.
-/

noncomputable section

namespace AdS4CFT3.FreundRubin
abbrev I4 := Fin 4
abbrev I7 := Fin 7
abbrev I11 := Sum I4 I7

/-- Sign of an ordered pair, zero on repetitions. -/
def orderSign (a b : I4) : ℤ := if a = b then 0 else if a < b then 1 else -1

/-- Levi-Civita orientation symbol with ε₀₁₂₃=+1. Product of all pair signs. -/
def eps (a b c d : I4) : ℤ :=
  orderSign a b * orderSign a c * orderSign a d * orderSign b c * orderSign b d * orderSign c d

theorem eps_normalized : eps 0 1 2 3 = 1 := by decide

theorem eps_alternating : ∀ a b c d : I4, eps b a c d = -eps a b c d ∧
    eps a c b d = -eps a b c d ∧ eps a b d c = -eps a b c d := by decide

def sign4 (a : I4) : ℤ := if a=1 then -1 else 1
def diag4 (a b : I4) : ℤ := if a=b then sign4 a else 0
def sign11 : I11 → ℤ := Sum.elim sign4 (fun _ => 1)
def metric (i j : I11) : ℝ := if i=j then (sign11 i : ℝ) else 0

def eps11 : I11 → I11 → I11 → I11 → ℤ
  | .inl a, .inl b, .inl c, .inl d => eps a b c d
  | _, _, _, _ => 0

def fourForm (f : ℝ) (a b c d : I11) : ℝ := f * (eps11 a b c d : ℝ)

/-- Three raised indices, written in frame components. -/
def partialNorm (f : ℝ) (i j : I11) : ℝ := ∑ a : I11, ∑ b : I11, ∑ c : I11,
  (sign11 a : ℝ) * (sign11 b : ℝ) * (sign11 c : ℝ) *
    fourForm f i a b c * fourForm f j a b c

def normF (f : ℝ) : ℝ := ∑ i : I11, (sign11 i : ℝ) * partialNorm f i i

private theorem partial_contract : ∀ i j : I4, (∑ a : I4, ∑ b : I4, ∑ c : I4,
    sign4 a * sign4 b * sign4 c * eps i a b c * eps j a b c) = -6 * diag4 i j := by decide

theorem metric_ads (i j : I4) : metric (.inl i) (.inl j) = (diag4 i j : ℝ) := by
  by_cases h : i=j <;> simp [metric, sign11, diag4, h]
theorem metric_sphere (i j : I7) :
    metric (.inr i) (.inr j) = if i=j then 1 else 0 := by simp [metric, sign11]

theorem partialNorm_ads (f : ℝ) (i j : I4) :
    partialNorm f (.inl i) (.inl j) = -6*f^2 * metric (.inl i) (.inl j) := by
  have h := congrArg (fun n : ℤ => (n:ℝ)) (partial_contract i j)
  push_cast at h
  rw [metric_ads]
  simp only [partialNorm, Fintype.sum_sum_type, sign11, Sum.elim_inl, Sum.elim_inr,
    fourForm, eps11, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
  calc
    _ = f^2 * ∑ a : I4, ∑ b : I4, ∑ c : I4,
      (sign4 a : ℝ) * sign4 b * sign4 c * eps i a b c * eps j a b c := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro c _
        ring
    _ = _ := by rw [h]; ring

theorem partialNorm_sphere_left (f : ℝ) (i : I7) (j : I11) : partialNorm f (.inr i) j = 0 := by
  simp [partialNorm, fourForm, eps11]
theorem partialNorm_sphere_right (f : ℝ) (i : I11) (j : I7) : partialNorm f i (.inr j) = 0 := by
  simp [partialNorm, fourForm, eps11]

theorem normF_eq (f : ℝ) : normF f = -24*f^2 := by
  simp [normF, Fintype.sum_sum_type, partialNorm_sphere_left, partialNorm_ads, metric_ads,
    sign11, Fin.sum_univ_four, diag4, sign4]; ring

/-- Stress-energy in the conventional trace-reversed 11d bosonic equation
R_MN = (F_MPQR F_N^PQR − (1/12) g_MN F_PQRS F^PQRS)/12.
The normalization of the dynamical equation is physical input. -/
def fluxRicci (f : ℝ) (i j : I11) : ℝ :=
  (partialNorm f i j - metric i j * normF f / 12) / 12

theorem fluxRicci_ads (f : ℝ) (i j : I4) :
    fluxRicci f (.inl i) (.inl j) = -(f^2/3) * metric (.inl i) (.inl j) := by
  rw [fluxRicci, partialNorm_ads, normF_eq]; ring

theorem fluxRicci_sphere (f : ℝ) (i j : I7) :
    fluxRicci f (.inr i) (.inr j) = f^2/6 * metric (.inr i) (.inr j) := by
  rw [fluxRicci, partialNorm_sphere_left, normF_eq]; ring

theorem fluxRicci_mixed (f : ℝ) (i : I4) (j : I7) :
    fluxRicci f (.inl i) (.inr j) = 0 ∧ fluxRicci f (.inr j) (.inl i) = 0 := by
  simp [fluxRicci, partialNorm_sphere_left, partialNorm_sphere_right, metric]

/-- AdS Ricci obtained in the previously computed Poincaré metric,
transformed by the inverse conformal vierbein (z/L) on each index. -/
def adsFrameRicci (L z : ℝ) (i j : I4) : ℝ :=
  (z/L)^2 * Geometry.Curvature.ricci L z i j

theorem adsFrameRicci_eq (L z : ℝ) (hL : L ≠ 0) (hz : z ≠ 0) (i j : I4) :
    adsFrameRicci L z i j = -(3/L^2) * metric (.inl i) (.inl j) := by
  have heq : Geometry.Curvature.flat i j = diag4 i j := by
    by_cases h : i=j <;> simp [Geometry.Curvature.flat, Geometry.Curvature.kr, diag4, sign4, h]
  rw [adsFrameRicci, Geometry.Curvature.ricci_eq L z hL hz, Geometry.Curvature.metric, heq, metric_ads]
  field_simp

/-- The model Einstein coefficients of a radius-R constant-sectional-curvature
seven-sphere. Defined as the trace of K=+1/R² curvature; realization by the
round sphere metric is an independent geometry question. -/
def delta7 (i j : I7) : ℤ := if i=j then 1 else 0
def sphereRiemann (R : ℝ) (i j k l : I7) : ℝ :=
  ((delta7 i k : ℝ) * delta7 j l - delta7 i l * delta7 j k) / R^2
def sphereRicci (R : ℝ) (i j : I7) : ℝ := ∑ k : I7, sphereRiemann R k i k j

private theorem sphere_trace : ∀ i j : I7,
    ∑ k : I7, (delta7 k k * delta7 i j - delta7 k j * delta7 i k) = 6 * delta7 i j := by decide

theorem sphereRicci_eq (R : ℝ) (i j : I7) :
    sphereRicci R i j = 6/R^2 * metric (.inr i) (.inr j) := by
  have h := congrArg (fun n : ℤ => (n:ℝ)) (sphere_trace i j)
  push_cast at h
  simp only [sphereRicci, sphereRiemann, ← Finset.sum_div, h, metric_sphere]
  by_cases hij : i=j <;> simp [delta7, hij]

/-- The two complete diagonal blocks, for every pair of frame indices. -/
def EinsteinBlocks (L R z f : ℝ) : Prop :=
  (∀ i j : I4, adsFrameRicci L z i j = fluxRicci f (.inl i) (.inl j)) ∧
  (∀ i j : I7, sphereRicci R i j = fluxRicci f (.inr i) (.inr j))

theorem block_equations_iff (L R z f : ℝ) (hL : L ≠ 0) (hz : z ≠ 0) :
    EinsteinBlocks L R z f ↔ f^2 = 9/L^2 ∧ f^2 = 36/R^2 := by
  constructor
  · rintro ⟨h1,h2⟩
    have ha := h1 0 0; have hs := h2 0 0
    rw [adsFrameRicci_eq L z hL hz, fluxRicci_ads, metric_ads] at ha
    rw [sphereRicci_eq, fluxRicci_sphere, metric_sphere] at hs
    norm_num [diag4, sign4] at ha hs
    constructor
    · linear_combination -3 * ha
    · linear_combination -6 * hs
  · rintro ⟨ha,hs⟩
    constructor
    · intro i j; rw [adsFrameRicci_eq L z hL hz, fluxRicci_ads, ha]; ring
    · intro i j; rw [sphereRicci_eq, fluxRicci_sphere, hs]; ring

theorem sphere_radius_eq_twice_ads (L R z f : ℝ) (hL : 0<L) (hR : 0<R) (hz : z ≠ 0)
    (h : EinsteinBlocks L R z f) : R = 2*L := by
  obtain ⟨ha,hs⟩ := (block_equations_iff L R z f hL.ne' hz).1 h
  have hq := ha.symm.trans hs
  field_simp at hq
  nlinarith only [hq, hL, hR, sq_nonneg (R-2*L)]

theorem electric_flux_eq_three_over_ads (L R z f : ℝ) (hL : 0<L) (hz : z ≠ 0) (hf : 0≤f)
    (h : EinsteinBlocks L R z f) : f = 3/L := by
  obtain ⟨ha,_⟩ := (block_equations_iff L R z f hL.ne' hz).1 h
  apply (sq_eq_sq₀ hf (by positivity : 0≤3/L)).mp
  rw [ha]; ring

theorem positive_solution (L z : ℝ) (hL : 0<L) (hz : z ≠ 0) :
    EinsteinBlocks L (2*L) z (3/L) := by
  rw [block_equations_iff L _ z _ hL.ne' hz]
  constructor <;> field_simp <;> ring

end AdS4CFT3.FreundRubin
