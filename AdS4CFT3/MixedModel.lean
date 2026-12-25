import AdS4CFT3.RealMassModel
import AdS4CFT3.TiltedGas
/-! # Two-source canonical Fermi determinant on the positive mixed slice
The independent coordinate source is n=iw, while the real momentum mass
shifts every Cauchy link. Retain the original determinant, then evaluate
its integrand pointwise. Nosaka (2401.11484), (3.2)-(3.3), M=0,
with conventional masses in that paper π times those used here. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology
def mask {n:ℕ} (w a:ℝ) (k:ℕ) (x:Vec n):=Tilt.maskedMinor k w x*exp (-RealMass.delta a k x)
def Z (w a:ℝ) (k n:ℕ):=(∫x:Vec n,mask w a k x)/(n.factorial:ℝ)
def free (w a:ℝ) (k n:ℕ):= -log (Z w a k n)
lemma mask_cont {k:ℕ} (hk:0<k) (w a:ℝ) (n:ℕ) : Continuous (@mask n w a k):=by
  unfold mask Tilt.maskedMinor;exact ((continuous_exp.comp ((continuous_const.mul total_cont).div_const 2)).mul (continuous_minor hk)).mul (continuous_exp.comp (RealMass.delta_cont a k).neg)
lemma nonneg {k:ℕ} (hk:0<k) {n:ℕ} (w a:ℝ) (x:Vec n):0≤mask w a k x:=
  mul_nonneg (mul_nonneg (exp_pos _).le (minor_bounds hk x).1) (exp_pos _).le
lemma mask_int {k:ℕ} (hk:0<k) {w:ℝ} (hw:|w|<1) (a:ℝ) (n:ℕ):Integrable (@mask n w a k):=by
  apply (Tilt.mask_int hk n hw).mono' (mask_cont hk w a n).aestronglyMeasurable
  exact .of_forall fun x=>by rw [Real.norm_of_nonneg (nonneg hk w a x)];exact mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (minor_bounds hk x).1) (exp_le_one_iff.mpr (neg_nonpos.mpr (RealMass.delta_nonneg a k x)))
lemma mask_boltz {k n:ℕ} (hk:0<k) {x:Vec n} (hx:Function.Injective x) (w a:ℝ):
    mask w a k x=(4*π*(k:ℝ))⁻¹^n*exp (-(matrixEnergy k x-w*total x/2+RealMass.delta a k x)) := by
  rw [mask,Tilt.energy_eq hk hx,mul_assoc,←exp_add];congr 2;ring
lemma Zpos {k:ℕ} (hk:0<k) {w:ℝ} (hw:|w|<1) (a:ℝ) (n:ℕ) : 0<Z w a k n := by
  let x (i:Fin n):ℝ:=i.val
  have hx:Function.Injective x:=by intro i j h;apply Fin.ext;dsimp [x] at h;exact_mod_cast h
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have hp:0<mask w a k x:=by rw [mask_boltz hk hx];positivity
  exact div_pos (integral_pos_of_integrable_nonneg_ne_zero (mask_cont hk w a n) (mask_int hk hw a n) (nonneg hk w a) hp.ne') (by positivity)
/-- Product of the coordinate one-particle weight with the genuine shifted
hyperbolic determinant, using the exact hyperbolic Cauchy identity. -/
def fredIntegrand {n:ℕ} (k:ℕ) (d:ℝ) (t:ℂ) (x:Vec n):ℂ:=
  Complex.exp (-Complex.I*t*(total x)/2)*((2*(π:ℂ)*k)^n)⁻¹*
    (∏i,(boltz (x i):ℂ))*(hyperRatio (fun i=>Mirror.scaled k x i+d) (Mirror.scaled k x):ℂ)
def fredholm (k n:ℕ) (d:ℝ) (t:ℂ) := (∫x:Vec n,fredIntegrand k d t x)/(n.factorial:ℂ)
lemma fred_identity {k n:ℕ} (hk:0<k) (w d:ℝ) (x:Vec n) :
    fredIntegrand k d (Complex.I*w) x=(mask w |d/2| k x:ℝ) := by
  have hk':(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have hπ:(π:ℂ)≠0:=by exact_mod_cast pi_pos.ne'
  have hp: -Complex.I*(Complex.I*w)*(total x)/2=((w*total x/2:ℝ):ℂ):=by push_cast;linear_combination (-(w:ℂ)*(total x:ℝ)/2)*Complex.I_sq
  unfold fredIntegrand;rw [hp,Mirror.ratio_mask,Complex.ofReal_mul,RealMass.mask_eq]
  unfold mask Tilt.maskedMinor;rw [RealMass.delta_a_abs]
  push_cast;rw [show ∀a b c d:ℂ,a*b*c*d=a*b*(c*d) by intros;ring] <;> try skip
  have hu:=Mirror.unshifted hk x
  linear_combination (norm:= (field_simp [hk',hπ] <;> ring)) (Complex.exp ((w:ℂ)*(total x:ℝ)/2)*((2*(π:ℂ)*k)^n)⁻¹*
    Complex.exp (-(RealMass.delta (d/2) k x:ℝ)))*hu
theorem positive_fredholm {k:ℕ} (hk:0<k) (n:ℕ) (d w:ℝ) :
    fredholm k n d (Complex.I*w)=(Z w |d/2| k n:ℝ) := by
  unfold fredholm Z;simp_rw [fred_identity hk,integral_complex_ofReal];push_cast;rfl
end AdS4CFT3.MassGas.Mixed
