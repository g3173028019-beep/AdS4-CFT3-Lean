import AdS4CFT3.AnnularRTAngularArea

/-!
# Coarea Jacobian on charts whose angular projection folds

Neither parameter is required to be the polar angle. We compute the
Gram determinant of two arbitrary chart tangents and all three minors
of their polar-coordinate derivatives. On a regular branch, its surface
area therefore dominates the area spent along the level-angle curves,
times the actual Jacobian for replacing the second parameter by angle.
At a critical point the same determinant inequality is still defined.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def polarMinor (v w x y : ℝ) := v*y-w*x

def fullPolarGram (t v w k x y j : ℝ) :=
  polarMinor v k x j^2+ang t*polarMinor w k y j^2+polarMinor v w x y^2/ang t

theorem full_gram_identity {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (v w k x y j : ℝ) :
    polarInner t v w k v w k*polarInner t x y j x y j-(polarInner t v w k x y j)^2=
      fullPolarGram t v w k x y j/(t^2)^2 := by
  unfold fullPolarGram polarInner polarMinor
  field_simp [(ang_pos I).ne',I.1.ne'] <;> ring

theorem full_gram_nonnegative {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (v w k x y j : ℝ) :
    0≤fullPolarGram t v w k x y j := add_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg (ang_pos I).le (sq_nonneg _)))
    (div_nonneg (sq_nonneg _) (ang_pos I).le)

theorem true_full_polar_area {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u φ v w k x y j : ℝ) :
    areaGram (polarPoint t u φ) (polarTangent t u φ v w k) (polarTangent t u φ x y j)=
      sqrt (fullPolarGram t v w k x y j)/t^2 := by
  unfold areaGram; simp only [polar_metric I]; rw [full_gram_identity I,
    sqrt_div (full_gram_nonnegative I _ _ _ _ _ _),sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem regular_or_critical_coarea {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u θ v w k x y j : ℝ) :
    meridianLength t (polarMinor v k x j) (polarMinor w k y j) ≤
      areaGram (polarPoint t u θ) (polarTangent t u θ v w k) (polarTangent t u θ x y j) := by
  rw [true_full_polar_area I]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sqrt_le_sqrt; unfold fullPolarGram; exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (ang_pos I).le)

theorem polar_speed_homogeneous {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (k v w : ℝ) :
    meridianLength t (k*v) (k*w)=|k| *meridianLength t v w := by
  unfold meridianLength
  rw [show (k*v)^2+ang t*(k*w)^2=k^2*(v^2+ang t*w^2) by ring,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
  ring

theorem coarea_at_submersion {t j : ℝ} (I : t∈Ioo (0:ℝ) 1) (J : j≠0) (u θ v w k x y : ℝ) :
    |j| *meridianLength t (v-k*x/j) (w-k*y/j) ≤
      areaGram (polarPoint t u θ) (polarTangent t u θ v w k) (polarTangent t u θ x y j) := by
  rw [←polar_speed_homogeneous I]
  have l : j*(v-k*x/j)=polarMinor v k x j := by unfold polarMinor; field_simp [J] <;> ring
  have h : j*(w-k*y/j)=polarMinor w k y j := by unfold polarMinor; field_simp [J] <;> ring
  rw [l,h]; exact regular_or_critical_coarea I _ _ _ _ _ _ _ _

theorem pure_angular_critical {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (u θ v w x y : ℝ) :
    areaGram (polarPoint t u θ) (polarTangent t u θ v w 0) (polarTangent t u θ x y 0)=
      |polarMinor v w x y| /(t^2*sqrt (ang t)) := by
  rw [true_full_polar_area I]
  unfold fullPolarGram; simp only [polarMinor,mul_zero,zero_mul,zero_sub,sub_zero,zero_pow (by decide : 2≠0),add_zero,zero_add]
  rw [sqrt_div (sq_nonneg _),sqrt_sq_eq_abs]; ring

#print axioms regular_or_critical_coarea
#print axioms coarea_at_submersion
end AdS4CFT3.AnnularRT
