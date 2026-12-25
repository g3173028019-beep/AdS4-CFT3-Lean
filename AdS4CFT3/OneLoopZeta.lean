import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
/-! # The absolute zeta normalization of the round S³ spectral products
For integer frequencies n=1,2,... the zeta function is ζ(s); for frequencies
n+1/2, n≥0, it is (2^s−1)ζ(s). The latter is *identified with its actual
convergent spectral series* before evaluation by analytic continuation at zero.
-/
noncomputable section
namespace AdS4CFT3.OneLoop
open Filter Complex
open scoped Topology
def halfZeta (s : ℂ) := ((2:ℂ)^s-1)*riemannZeta s

theorem halfZeta_spectral {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n : ℕ => 1/((n:ℂ)+1/2)^s) (halfZeta s) := by
  let f (n : ℕ) := 1/(n:ℂ)^s
  have hf : HasSum f (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    exact (Complex.summable_one_div_nat_cpow.mpr hs).hasSum
  let b : ℂ := (2:ℂ)^s
  have hb : b ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have htwo (w : ℂ) : (2*w)^s=(2:ℂ)^s*w^s := by simpa using Complex.natCast_mul_cpow 2 w s
  have he : HasSum (fun n : ℕ => f (2*n)) (b⁻¹*riemannZeta s) := by
    apply (hf.mul_left b⁻¹).congr_fun;intro n
    unfold f b;push_cast
    rw [htwo]
    ring
  have ho : Summable (fun n : ℕ => f (2*n+1)) :=
    hf.summable.comp_injective (i:=fun n : ℕ => 2*n+1) (by intro m n h;change 2*m+1=2*n+1 at h;omega)
  have hsum := (he.even_add_odd ho.hasSum).unique hf
  have ho2 : HasSum (fun n : ℕ => f (2*n+1)) (riemannZeta s-b⁻¹*riemannZeta s) := by
    convert ho.hasSum using 1;linear_combination -hsum
  have hh : HasSum (fun n : ℕ => 1/((n:ℂ)+1/2)^s)
      (b*(riemannZeta s-b⁻¹*riemannZeta s)) := by
    apply (ho2.mul_left b).congr_fun;intro n;unfold f
    have hscl : ((2*n+1:ℕ):ℂ)=2*((n:ℂ)+1/2) := by push_cast;ring
    rw [hscl,htwo]
    change 1/_=b*(1/(b*_))
    field_simp
  convert hh using 1
  change (b-1)*riemannZeta s=b*_
  field_simp
/-- The half-integer spectrum's logarithmic derivative constant, including sign. -/
theorem halfZeta_deriv_zero :
    deriv halfZeta 0 = -(Real.log 2:ℂ)/2 := by
  have hpow := (Complex.hasStrictDerivAt_const_cpow (x:=(2:ℂ)) (y:=0) (.inl (by norm_num))).hasDerivAt
  have h := (hpow.sub_const 1).mul (differentiableAt_riemannZeta (s:=0) (by norm_num)).hasDerivAt
  change HasDerivAt halfZeta _ 0 at h
  rw [h.deriv,riemannZeta_zero]
  simp only [Complex.cpow_zero,one_mul,sub_self,zero_mul,add_zero,←Complex.ofReal_ofNat (n:=2),
    ←Complex.ofReal_log (by norm_num : (0:ℝ)≤2)]
  ring
/-- The zeta determinant of the squared integer frequencies: exp[−2ζ'(0)].
The square is counted once per root before multiplication by the Weyl root. -/
def vectorZero : ℝ := Real.exp (-2*(deriv riemannZeta 0).re)
/-- The *inverse* zeta determinant of the squared positive half-integer frequencies.
The sign here is opposite to a determinant in the numerator. -/
def chiralZero : ℝ := Real.exp (2*(deriv halfZeta 0).re)
theorem vectorZero_eq : vectorZero = 2*Real.pi := by
  unfold vectorZero;rw [deriv_riemannZeta_zero]
  have h : Complex.log (2*(Real.pi:ℂ)) = (Real.log (2*Real.pi):ℂ) := by
    rw [Complex.ofReal_log (by positivity)];push_cast;rfl
  rw [h]
  norm_num [Complex.div_re,Complex.normSq_ofNat,Complex.neg_re,Complex.neg_im,
    Real.exp_log (by positivity : 0<2*Real.pi)]
  rw [show -(2*(-Real.log (2*Real.pi)/2))=Real.log (2*Real.pi) by ring,Real.exp_log (by positivity)]
theorem chiralZero_eq : chiralZero = 1/2 := by
  unfold chiralZero;rw [halfZeta_deriv_zero]
  rw [show -((Real.log 2:ℝ):ℂ)/2= ((-(Real.log 2)/2:ℝ):ℂ) by push_cast;rfl]
  simp only [Complex.ofReal_re]
  rw [show 2*(-Real.log 2/2) = -Real.log 2 by ring,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num
#print axioms halfZeta_spectral
#print axioms chiralZero_eq
#print axioms vectorZero_eq
end AdS4CFT3.OneLoop
