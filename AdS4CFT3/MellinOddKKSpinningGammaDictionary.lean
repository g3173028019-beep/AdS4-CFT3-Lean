import AdS4CFT3.MellinOddKKSpinningFreeNorm
import AdS4CFT3.MellinOddKKLoopPoleCalculus
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
/-!
# Absolute generalized-free spin–twist denominator on every odd charge

This evaluates the J-independent and all six J-dependent Gamma factors
in the independently supplied generalized-free average (ACR, eq. 2.14).
It derives the scalar calibration needed by the spinning cut, rather
than introducing it as another assumption in each charge channel.
-/
namespace AdS4CFT3.MellinOddKKSpinningGammaDictionary
open MellinOddKKFiniteTwistCutFrame (free f h)
open MellinOddKKLoopPoleCalculus (half_step)
open MellinOddKKSpinningFreeNorm (observed gamma coord spin)
noncomputable section
def common (m b:ℕ):ℚ:=
  45*4^(2*b+1)*(2*(b:ℚ)+2)*(2*b+3)*f m*f (m+b+4)/
  (f (2*b+4)*f (2*b+6)*h (m+4)*f (m-b))
def scalarShell (m b:ℕ):ℚ:=
  h (m+1)*f (2*m+5)*h (m+b+5)/(h (2*m+5)*f (m+4)*h (m-b+1))
theorem scalar_units (m b:ℕ):common m b*scalarShell m b=free m b:=by
  unfold common scalarShell free MellinOddKKFiniteTwistCutFrame.normShell
  simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring
theorem halfGamma (n:ℕ):Real.Gamma ((n:ℝ)+1/2)=(h n:ℝ)*Real.sqrt Real.pi:=by
  induction n with
  | zero=>rw [Nat.cast_zero,zero_add,Real.Gamma_one_half_eq,show h 0=1 by decide +kernel];norm_num
  | succ n ih=>
    rw [show ((n+1:ℕ):ℝ)+1/2=((n:ℝ)+1/2)+1 by push_cast;ring,
      Real.Gamma_add_one (by positivity),ih,half_step];push_cast;ring
theorem integerGamma (n:ℕ):Real.Gamma ((n:ℝ)+1)=(f n:ℝ):=by
  simpa only [f,Rat.cast_natCast] using Real.Gamma_nat_eq_factorial n

def fixed (p t:ℝ):ℝ:=45*Real.sqrt Real.pi*(4:ℝ)^(p-2)*(p-1)*p*
  Real.Gamma ((t-1)/2)*Real.Gamma ((p+t)/2+2)/
  (Real.Gamma (p+2)*Real.Gamma (p+4)*Real.Gamma ((t+6)/2)*Real.Gamma ((t-p)/2+1))
def odd (b:ℕ):ℝ:=2*b+3
theorem fixed_original {m b:ℕ} (hb:b≤m):fixed (odd b) (odd m)=(common m b:ℝ):=by
  have F (n:ℕ) {x:ℝ} (E:x=(n:ℝ)+1):Real.Gamma x=(f n:ℝ):=E ▸ integerGamma n
  have H (n:ℕ) {x:ℝ} (E:x=(n:ℝ)+1/2):Real.Gamma x=(h n:ℝ)*Real.sqrt Real.pi:=E ▸ halfGamma n
  unfold fixed odd common
  rw [show 2*(b:ℝ)+3-2=((2*b+1:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast,
    F m (by ring),F (m+b+4) (by push_cast;ring),
    F (2*b+4) (by push_cast;ring),F (2*b+6) (by push_cast;ring),
    H (m+4) (by push_cast;ring),F (m-b) (by rw [Nat.cast_sub hb];ring)]
  push_cast
  rw [show 2*(b:ℝ)+3-1=2*b+2 by ring]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  have rt:Real.sqrt Real.pi≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [rt] <;> ring

theorem dependent_original {m b:ℕ} (hb:b≤m):observed m b 0=(scalarShell m b:ℝ):=by
  have F (n:ℕ) {x:ℝ} (E:x=(n:ℝ)+1):Real.Gamma x=(f n:ℝ):=E ▸ integerGamma n
  have H (n:ℕ) {x:ℝ} (E:x=(n:ℝ)+1/2):Real.Gamma x=(h n:ℝ)*Real.sqrt Real.pi:=E ▸ halfGamma n
  unfold observed gamma coord
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Nat.cast_zero,add_zero,mul_zero,zero_add,one_mul]
  push_cast
  rw [H (m+1) (by push_cast;ring),F (2*m+5) (by push_cast;ring),
    H (m+b+5) (by push_cast;ring),H (2*m+5) (by push_cast;ring),
    F (m+4) (by push_cast;ring),H (m-b+1) (by push_cast [Nat.cast_sub hb];ring)]
  unfold scalarShell;push_cast
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'] <;> ring
theorem full {m b:ℕ} (hb:b≤m) (J:ℕ):
    fixed (odd b) (odd m)*observed m b J=(spin m b J:ℝ):=by
  apply MellinOddKKSpinningFreeNorm.normalized hb
  rw [fixed_original hb,dependent_original hb,←Rat.cast_mul,scalar_units]
#print axioms full
end
end AdS4CFT3.MellinOddKKSpinningGammaDictionary
