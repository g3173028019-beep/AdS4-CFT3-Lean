import AdS4CFT3.SechFourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Opposite Chern–Simons phases with a common Gaussian regulator
The complex square root in the Fourier transform cancels against its conjugate.
The resulting kernel is continuous through ε=0 and uniformly bounded on ε≥0.
-/
noncomputable section
namespace AdS4CFT3.Oscillatory
open MeasureTheory Filter
open scoped Topology ComplexConjugate
def den (a ε : ℝ) : ℂ := ε - (a:ℂ)*Complex.I
def wave (a ε x : ℝ) : ℂ := Complex.exp (-den a ε * (x:ℂ)^2)
def damp (a ε t : ℝ) : ℂ := Complex.exp (-((t:ℂ)^2)/(4*den a ε))
def gaussCoeff (a ε t : ℝ) : ℂ := ∫ x : ℝ, char t x * wave a ε x
def paired (a ε t s : ℝ) : ℂ :=
  ((Real.pi/‖den a ε‖ : ℝ):ℂ) * damp a ε t * conj (damp a ε s)
@[simp] theorem den_re (a ε : ℝ) : (den a ε).re = ε := by simp [den]
@[simp] theorem den_im (a ε : ℝ) : (den a ε).im = -a := by simp [den]
theorem den_bound {a : ℝ} (ha : 0<a) (ε : ℝ) : a ≤ ‖den a ε‖ := by
  simpa [abs_of_pos ha] using Complex.abs_im_le_norm (den a ε)
theorem den_ne {a : ℝ} (ha : 0<a) (ε : ℝ) : den a ε ≠ 0 :=
  norm_ne_zero_iff.mp (ha.trans_le (den_bound ha ε)).ne'
theorem wave_norm (a ε x : ℝ) : ‖wave a ε x‖ = Real.exp (-ε*x^2) := by
  rw [wave,Complex.norm_exp,←Complex.ofReal_pow,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Complex.neg_re,den_re]
theorem wave_integrable (a : ℝ) {ε : ℝ} (he : 0<ε) : Integrable (wave a ε) :=
  integrable_cexp_neg_mul_sq (by simpa using he)
theorem coeff_eval (a : ℝ) {ε : ℝ} (he : 0<ε) (t : ℝ) :
    gaussCoeff a ε t = ((Real.pi:ℂ)/den a ε)^(1/2:ℂ) * damp a ε t := by
  unfold gaussCoeff char wave damp
  have h := fourierIntegral_gaussian (b:=den a ε) (by simpa using he) (t:ℂ)
  convert h using 2
  funext x
  push_cast
  rw [show (t:ℂ)*x*Complex.I=Complex.I*t*x by ring]

private theorem half_norm (z : ℂ) : ‖z^(1/2:ℂ)‖^2 = ‖z‖ := by
  rw [← norm_pow, ← Complex.cpow_mul_nat]
  norm_num
theorem coeff_paired {a ε : ℝ} (he : 0<ε) (t s : ℝ) :
    gaussCoeff a ε t * conj (gaussCoeff a ε s) = paired a ε t s := by
  rw [coeff_eval a he,coeff_eval a he,map_mul,paired]
  let c := ((Real.pi:ℂ)/den a ε)^(1/2:ℂ)
  change (c * _) * (conj c * _) = _
  rw [show (c*damp a ε t)*(conj c*conj (damp a ε s))=
      c*conj c*damp a ε t*conj (damp a ε s) by ring,Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq,half_norm,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
private theorem damp_norm (a : ℝ) {ε : ℝ} (he : 0≤ε) (t : ℝ) : ‖damp a ε t‖ ≤ 1 := by
  rw [damp,Complex.norm_exp,Real.exp_le_one_iff]
  have hre : ((4:ℂ)*den a ε).re = 4*ε := by simp [Complex.mul_re]
  rw [div_eq_mul_inv,←Complex.ofReal_pow,←Complex.ofReal_neg,Complex.re_ofReal_mul,
    Complex.inv_re,hre]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t))
    (div_nonneg (by positivity) (Complex.normSq_nonneg _))
theorem paired_bound {a ε : ℝ} (ha : 0<a) (he : 0≤ε) (t s : ℝ) :
    ‖paired a ε t s‖ ≤ Real.pi/a := by
  have hb := ha.trans_le (den_bound ha ε)
  rw [paired,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    RCLike.norm_conj]
  calc _ ≤ (Real.pi/‖den a ε‖)*1*1 :=
        mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left (damp_norm a he t) (by positivity))
          (damp_norm a he s) (by positivity) (by positivity)
       _ ≤ _ := by simpa using div_le_div_of_nonneg_left Real.pi_pos.le ha (den_bound ha ε)
theorem continuous_paired {a : ℝ} (ha : 0<a) (t s : ℝ) :
    Continuous (fun ε => paired a ε t s) := by
  have hd : Continuous (den a) := by unfold den;fun_prop
  have hn : ∀ ε, ‖den a ε‖ ≠ 0 := fun ε => norm_ne_zero_iff.mpr (den_ne ha ε)
  have h4 : ∀ ε, (4:ℂ)*den a ε ≠ 0 := fun ε => mul_ne_zero (by norm_num) (den_ne ha ε)
  unfold paired damp
  fun_prop (disch := assumption)
theorem char_add (p q x : ℝ) : char p x*char q x = char (p+q) x := by
  unfold char;rw [←Complex.exp_add];congr 1;push_cast;ring
theorem char_conj (p x : ℝ) : conj (char p x) = char (-p) x := by
  unfold char;rw [←Complex.exp_conj];simp
private theorem damp_zero {a : ℝ} (ha : 0<a) (t : ℝ) :
    damp a 0 t = char (-t^2/(4*a)) 1 := by
  unfold damp char
  congr 1
  simp only [mul_one,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_ofNat,den,Complex.ofReal_zero,zero_sub,div_eq_mul_inv,
    mul_inv_rev,inv_neg,Complex.inv_I]
  push_cast; ring
theorem paired_zero {a : ℝ} (ha : 0<a) (t s : ℝ) :
    paired a 0 t s = ((Real.pi/a:ℝ):ℂ)*char ((s^2-t^2)/(4*a)) 1 := by
  have hb : ‖den a 0‖ = a := by simp [den,abs_of_pos ha]
  rw [paired,hb,mul_assoc,damp_zero ha,damp_zero ha,char_conj,char_add]
  congr 3 <;> ring
#print axioms coeff_paired
#print axioms paired_zero
end AdS4CFT3.Oscillatory
