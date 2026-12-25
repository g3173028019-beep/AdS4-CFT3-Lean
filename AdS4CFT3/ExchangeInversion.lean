import AdS4CFT3.ExchangeSpectral
import AdS4CFT3.ExchangeAnalytic
import Mathlib.Analysis.RCLike.Sqrt

/-! # Spectral inversion in the squared channel variable
A positive-real exchange is a Stieltjes transform. We compute genuine
upper/lower complex half-plane boundary values of its explicit principal
root continuation and recover the very same spectral measure density
from their discontinuity. The negative real axis here is a continuation
in the channel energy squared, not another physical Euclidean momentum. -/

namespace AdS4CFT3.ExchangeInversion
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Density with respect to ds for the variable s=p², not dp. -/
def weight (a b s : ℝ) : ℝ := Real.sqrt s/(Real.pi*(s+a^2)*(s+b^2))

def value (a b : ℝ) (z : ℂ) : ℂ := ExchangeAnalytic.exchange a b (Complex.sqrt z)

/-- Direct measure/Jacobian normalization of the real Stieltjes formula.
This identifies which function the subsequent jump is meant to recover. -/
theorem weighted_integral {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : 0<x) :
    (∫ s in Ioi (0:ℝ), weight a b s/(s+x))=1/((a+b)*(a+Real.sqrt x)*(b+Real.sqrt x)) := by
  have hs := (ExchangeSpectral.spectral_integral ha hb (Real.sqrt_pos.mpr hx)).2
  rw [← integral_comp_rpow_Ioi_of_pos (g:=fun s => weight a b s/(s+x)) (p:=2) (by norm_num)]
  simp only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.rpow_two,smul_eq_mul]
  calc
    _ = ∫ p in Ioi (0:ℝ),(2/Real.pi)*ExchangeSpectral.spectral a b (Real.sqrt x) p := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro p hp
      dsimp only; unfold weight ExchangeSpectral.spectral ExchangeSpectral.atten ExchangeSpectral.lor
      rw [Real.sqrt_sq (show 0<p from hp).le,Real.sq_sqrt hx.le]
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ = _ := by
      rw [integral_const_mul,hs]
      field_simp [Real.pi_ne_zero,(add_pos ha hb).ne',(add_pos ha (Real.sqrt_pos.mpr hx)).ne',
        (add_pos hb (Real.sqrt_pos.mpr hx)).ne']

private def sidedRoot (σ : ℂ) (z : ℂ) : ℂ :=
  (Real.sqrt ((‖z‖+z.re)/2):ℂ)+σ*(Real.sqrt ((‖z‖-z.re)/2):ℂ)*Complex.I

private theorem sided_cont (σ : ℂ) : Continuous (sidedRoot σ) := by unfold sidedRoot; fun_prop

private theorem sided_value (σ : ℂ) {t : ℝ} (ht : 0<t) :
    sidedRoot σ ((-t^2:ℝ):ℂ)=σ*(t:ℂ)*Complex.I := by
  unfold sidedRoot
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg t),Complex.ofReal_re,
    add_neg_cancel,zero_div,Real.sqrt_zero,Complex.ofReal_zero,zero_add,sub_neg_eq_add]
  rw [show (t^2+t^2)/2=t^2 by ring,Real.sqrt_sq ht.le]

def upper : Set ℂ := {z | 0<z.im}
def lower : Set ℂ := {z | z.im<0}

/-- Along any approach from the upper half plane, the root at −t²
limits to +it. The lower result is −it; no branch value *assigned on*
the cut is used to infer either one-sided fact. -/
theorem root_upper {t : ℝ} (ht : 0<t) :
    Tendsto Complex.sqrt (𝓝[upper] ((-t^2:ℝ):ℂ)) (𝓝 ((t:ℂ)*Complex.I)) := by
  have h := (sided_cont (1:ℂ)).continuousAt (x:=((-t^2:ℝ):ℂ)) |>.continuousWithinAt (s:=upper) |>.tendsto
  rw [sided_value _ ht,one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0<z.im at hz
  rw [Complex.sqrt_eq_real_add_ite,if_pos hz.le]; rfl

theorem root_lower {t : ℝ} (ht : 0<t) :
    Tendsto Complex.sqrt (𝓝[lower] ((-t^2:ℝ):ℂ)) (𝓝 (-(t:ℂ)*Complex.I)) := by
  have h := (sided_cont (-1:ℂ)).continuousAt (x:=((-t^2:ℝ):ℂ)) |>.continuousWithinAt (s:=lower) |>.tendsto
  rw [sided_value _ ht,neg_one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z.im<0 at hz
  rw [Complex.sqrt_eq_real_add_ite,if_neg (not_le_of_gt hz)]; rfl

private theorem exchange_cont {A B z : ℂ} (hAB : A+B≠0) (hA : A+z≠0) (hB : B+z≠0) :
    ContinuousAt (ExchangeAnalytic.exchange A B) z := by
  unfold ExchangeAnalytic.exchange
  fun_prop (disch := exact mul_ne_zero (mul_ne_zero hAB hA) hB)

private theorem signed_difference {A B C : ℂ} (hAB : A+B≠0) (hAP : A+C≠0) (hAM : A-C≠0)
    (hBP : B+C≠0) (hBM : B-C≠0) :
    ExchangeAnalytic.exchange A B (-C)-ExchangeAnalytic.exchange A B C=
      (2*C)/((A^2-C^2)*(B^2-C^2)) := by
  have hAD : A^2-C^2≠0 := by rw [sq_sub_sq]; exact mul_ne_zero hAP hAM
  have hBD : B^2-C^2≠0 := by rw [sq_sub_sq]; exact mul_ne_zero hBP hBM
  unfold ExchangeAnalytic.exchange; simp only [←sub_eq_add_neg]; field_simp; ring

private theorem real_imaginary_add_ne {a : ℝ} (ha : 0<a) (t : ℝ) :
    (a:ℂ)+(t:ℂ)*Complex.I≠0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr; exact ha.ne' hr

/-- The two boundary limits recover the correctly normalized positive
Stieltjes density by (F₋−F₊)/(2πi), at *all* positive spectral energies.
No assumptions of generic distinct external energies are needed. -/
theorem spectral_inversion {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : 0<t) :
    ∃ u l : ℂ, Tendsto (value a b) (𝓝[upper] ((-t^2:ℝ):ℂ)) (𝓝 u) ∧
      Tendsto (value a b) (𝓝[lower] ((-t^2:ℝ):ℂ)) (𝓝 l) ∧
      (l-u)/(2*(Real.pi:ℂ)*Complex.I)=(weight a b (t^2):ℂ) := by
  let J := (t:ℂ)*Complex.I
  have hAB : (a:ℂ)+b≠0 := by norm_cast; linarith
  have ap : (a:ℂ)+J≠0 := real_imaginary_add_ne ha t
  have bp : (b:ℂ)+J≠0 := real_imaginary_add_ne hb t
  have am : (a:ℂ)-J≠0 := by simpa [J,sub_eq_add_neg] using real_imaginary_add_ne ha (-t)
  have bm : (b:ℂ)-J≠0 := by simpa [J,sub_eq_add_neg] using real_imaginary_add_ne hb (-t)
  refine ⟨ExchangeAnalytic.exchange a b J,ExchangeAnalytic.exchange a b (-J),
    (exchange_cont hAB ap bp).tendsto.comp (root_upper ht),?_,?_⟩
  · apply (exchange_cont hAB am bm).tendsto.comp
    simpa [J] using root_lower ht
  · rw [signed_difference hAB ap am bp bm]
    have hj : J^2=-(t:ℂ)^2 := by simp [J,mul_pow,Complex.I_sq]
    rw [hj,sub_neg_eq_add,sub_neg_eq_add]
    unfold weight; rw [Real.sqrt_sq ht.le]; push_cast
    have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    have hA : (a:ℂ)^2+(t:ℂ)^2≠0 := by norm_cast; positivity
    have hB : (b:ℂ)^2+(t:ℂ)^2≠0 := by norm_cast; positivity
    dsimp [J]; rw [add_comm ((t:ℂ)^2) ((a:ℂ)^2),add_comm ((t:ℂ)^2) ((b:ℂ)^2)]
    field_simp [Complex.I_ne_zero]

#print axioms weighted_integral
#print axioms spectral_inversion
end
end AdS4CFT3.ExchangeInversion
