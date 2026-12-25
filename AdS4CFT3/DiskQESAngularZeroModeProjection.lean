import AdS4CFT3.DiskQESAngularNonnegativeLeadingMode
import AdS4CFT3.DiskQESAngularPositiveModeWeak

/-!
# Physical zero-mode disk pairing with correct two-pi normalization

For an incoming axisymmetric mode the matched angular volume
is 2π, not π; the angular derivative is zero. All unmatched
positive outputs still vanish by the actual cosine mean.
Fubini then supplies integrability of the genuine radial
weak pairing from the full disk physical measured energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem zero_modal_cross_inner (m : ℕ) (u v : ℝ→ℝ) (t : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross 0 m u v (t,φ))=
      if m=0 then 2*π*modeWeakPair 0 u v t else 0 := by
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  have E:(fun φ:ℝ=>modalMeasuredCross 0 m u v (t,φ))=
      fun φ=>(radialWeight t*deriv u t*deriv v t)*cos ((m:ℝ)*φ):=by
    funext φ;unfold modalMeasuredCross fullCross harmonicJetR harmonicJetA waveFlux wave crossDensity
    simp;ring
  rw [E,intervalIntegral.integral_const_mul]
  by_cases H:m=0
  · subst m;simp [modeWeakPair];ring
  · rw [if_neg H,nonzero_cosine_mean (Nat.pos_of_ne_zero H),mul_zero]

theorem zero_modal_source_inner (m : ℕ) (j v : ℝ→ℝ) (t : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),modalSourcePair 0 m j v (t,φ))=
      if m=0 then 2*π*(j t*v t) else 0 := by
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  have E:(fun φ:ℝ=>modalSourcePair 0 m j v (t,φ))=
      fun φ=>(j t*v t)*cos ((m:ℝ)*φ):=by funext φ;unfold modalSourcePair;simp
  rw [E,intervalIntegral.integral_const_mul]
  by_cases H:m=0
  · subst m;simp;ring
  · rw [if_neg H,nonzero_cosine_mean (Nat.pos_of_ne_zero H),mul_zero]

theorem zero_modal_cross_unmatched {m : ℕ} (M : m≠0) (u v : ℝ→ℝ)
    (I : Integrable (modalMeasuredCross 0 m u v) diskMeasure):
    (∫x,modalMeasuredCross 0 m u v x ∂diskMeasure)=0 := by
  unfold diskMeasure at *
  rw [integral_prod _ I]
  have E:(fun t=>∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross 0 m u v (t,φ))=(fun _=>0):=by
    funext t;rw [zero_modal_cross_inner m u v t,if_neg M]
  rw [E];simp

theorem zero_modal_source_unmatched {m : ℕ} (M : m≠0) (j v : ℝ→ℝ)
    (I : Integrable (modalSourcePair 0 m j v) diskMeasure):
    (∫x,modalSourcePair 0 m j v x ∂diskMeasure)=0 := by
  unfold diskMeasure at *
  rw [integral_prod _ I]
  have E:(fun t=>∫φ in Ioc (0:ℝ) (2*π),modalSourcePair 0 m j v (t,φ))=(fun _=>0):=by
    funext t;rw [zero_modal_source_inner m j v t,if_neg M]
  rw [E];simp

theorem zero_modal_cross_integrable (u v : ℝ→ℝ)
    (I : Integrable (modalMeasuredCross 0 0 u v) diskMeasure):
    IntervalIntegrable (modeWeakPair 0 u v) volume 0 1 := by
  unfold diskMeasure at I
  have H:=I.integral_prod_left.const_mul ((2*π)⁻¹)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  apply H.congr
  apply ae_of_all;intro t
  change (2*π)⁻¹*(∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross 0 0 u v (t,φ))=modeWeakPair 0 u v t
  rw [zero_modal_cross_inner 0 u v t,if_pos rfl]
  field_simp [Real.pi_ne_zero]

theorem zero_modal_cross_projection (u v : ℝ→ℝ)
    (I : Integrable (modalMeasuredCross 0 0 u v) diskMeasure):
    (∫x,modalMeasuredCross 0 0 u v x ∂diskMeasure)=
      2*π*(∫t in (0:ℝ)..1,modeWeakPair 0 u v t) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T;change (∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross 0 0 u v (t,φ))=2*π*modeWeakPair 0 u v t
  rw [zero_modal_cross_inner,if_pos rfl]

theorem zero_modal_source_projection (j v : ℝ→ℝ)
    (I : Integrable (modalSourcePair 0 0 j v) diskMeasure):
    (∫x,modalSourcePair 0 0 j v x ∂diskMeasure)=
      2*π*(∫t in (0:ℝ)..1,j t*v t) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T;change (∫φ in Ioc (0:ℝ) (2*π),modalSourcePair 0 0 j v (t,φ))=2*π*(j t*v t)
  rw [zero_modal_source_inner,if_pos rfl]

#print axioms zero_modal_cross_projection
#print axioms zero_modal_cross_integrable
end AdS4CFT3.DiskQES.Angular
