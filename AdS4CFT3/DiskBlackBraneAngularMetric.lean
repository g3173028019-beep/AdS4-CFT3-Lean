import AdS4CFT3.DiskBlackBraneFreeMinimum

/-!
# Induced spatial metric of a nonaxisymmetric AdS₄ black-brane disk

Write p=∂ₜu and h=∂φu and scale out the angular conformal factor.
The determinant of the exact two-dimensional pullback, including the
off-diagonal component, is the radial Gram polynomial plus one positive
square h²/[(1−t²)(1−k)]. This identity holds for arbitrary azimuthal
variation and arbitrarily folded radial slopes; it is not a quadratic
variation or a symmetry ansatz for the competing surface.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

/-- The three reduced first-fundamental-form components in (t,φ). The
physical induced tensor has the common multiplier L²/t². -/
def metricTT (t k p : ℝ) := (1+t*p)^2/(1-k)+(ang t*p-t)^2/ang t
def metricTA (t k p h : ℝ) := h*((1+t*p)*t/(1-k)+(ang t*p-t))
def metricAA (t k h : ℝ) := ang t+h^2*(t^2/(1-k)+ang t)

def polarGram (t k p h : ℝ) := metricTT t k p*metricAA t k h-(metricTA t k p h)^2

theorem polar_determinant {t k : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (p h : ℝ) :
    polarGram t k p h=gram t k p+h^2/(ang t*(1-k)) := by
  unfold polarGram metricTT metricTA metricAA gram
  field_simp [(ang_pos ht).ne',(sub_pos.mpr hk).ne']
  unfold ang; ring

theorem polar_determinant_pos {t k : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (p h : ℝ) :
    0<polarGram t k p h := by
  rw [polar_determinant ht hk]
  exact add_pos_of_pos_of_nonneg (gram_pos ht hk p) (div_nonneg (sq_nonneg _) (mul_pos (ang_pos ht) (sub_pos.mpr hk)).le)

theorem inducedTT_pos {t k : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (p : ℝ) : 0<metricTT t k p := by
  have e : metricTT t k p=gram t k p/ang t := by
    unfold metricTT gram; field_simp [(ang_pos ht).ne',(sub_pos.mpr hk).ne'] <;> ring
  rw [e]; exact div_pos (gram_pos ht hk p) (ang_pos ht)

theorem inducedAA_pos {t k : ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : k<1) (h : ℝ) : 0<metricAA t k h :=
  add_pos_of_pos_of_nonneg (ang_pos ht) (mul_nonneg (sq_nonneg _) (add_nonneg (div_nonneg (sq_nonneg _) (sub_pos.mpr hk).le) (ang_pos ht).le))

def polarExcess (m : ℝ) (v r w : ℝ→ℝ) (t : ℝ) :=
  (sqrt (polarGram t (load m t (v t)) (r t) (w t))-1)/t^2

theorem polar_excess_ge {m t : ℝ} {v r w : ℝ→ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : load m t (v t)<1) :
    excessDensity m v r t≤polarExcess m v r w t := by
  unfold excessDensity polarExcess; rw [polar_determinant ht hk]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_sub_right; exact sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_pos (ang_pos ht) (sub_pos.mpr hk)).le))

theorem polar_excess_strict {m t : ℝ} {v r w : ℝ→ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : load m t (v t)<1)
    (h : w t≠0) : excessDensity m v r t<polarExcess m v r w t := by
  unfold excessDensity polarExcess; rw [polar_determinant ht hk]
  apply div_lt_div_of_pos_right _ (sq_pos_of_pos ht.1)
  apply sub_lt_sub_right
  apply (sqrt_lt_sqrt_iff (gram_pos ht hk _).le).mpr
  exact lt_add_of_pos_right _ (div_pos (sq_pos_of_ne_zero h) (mul_pos (ang_pos ht) (sub_pos.mpr hk)))

theorem polar_excess_eq_iff {m t : ℝ} {v r w : ℝ→ℝ} (ht : t∈Ioo (0:ℝ) 1) (hk : load m t (v t)<1) :
    polarExcess m v r w t=excessDensity m v r t ↔ w t=0 := by
  constructor
  · intro eq; by_contra h; exact (polar_excess_strict ht hk h).ne eq.symm
  · intro h; simp [polarExcess,excessDensity,polar_determinant ht hk,h]

/-- Per-azimuth area, with the vacuum divergence subtracted just once. -/
def azimuthArea (m : ℝ) (u p h : ℝ→ℝ→ℝ) (φ : ℝ) :=
  ∫t in (0:ℝ)..1, polarExcess m (u φ) (p φ) (h φ) t

def starArea (m : ℝ) (u p h : ℝ→ℝ→ℝ) := ∫φ in (0:ℝ)..(2*π), azimuthArea m u p h φ

theorem radial_average_lower {m φ : ℝ} {u p h : ℝ→ℝ→ℝ} (V : ExteriorGraph m (u φ) (p φ))
    (I : IntervalIntegrable (polarExcess m (u φ) (p φ) (h φ)) volume 0 1) :
    excessArea m (u φ) (p φ)≤azimuthArea m u p h φ := by
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr V.finite) I
  exact fun t ht=>polar_excess_ge ht (V.exterior t ht)

#print axioms polar_determinant
#print axioms radial_average_lower
end AdS4CFT3.DiskThermal.BlackBrane
