import AdS4CFT3.KKProductAbsolute
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
/-! The unreduced infinite tower corresponding to nonzero external
Dirac pairs. A four-dimensional Weyl summability hypothesis is exposed
as data; it is not asserted for a noncompact external geometry. -/
noncomputable section
namespace AdS4CFT3.CompactFourKK
open Matrix Polynomial RPSevenMellinSum LensDiracBasis LensUnsignedSeries KKProductEta
open scoped BigOperators Matrix
def energy (u x:ℝ):ℝ:=Real.sqrt (u^2+x^2)
theorem sq_energy (u x:ℝ):(energy u x)^2=u^2+x^2:=Real.sq_sqrt (by positivity)
theorem energy_ge_left {u x:ℝ} (hu:0≤u):u≤energy u x:=by rw [energy,Real.le_sqrt hu (by positivity)];linarith [sq_nonneg x]
theorem energy_ge_right {u x:ℝ} (hx:0≤x):x≤energy u x:=by rw [energy,Real.le_sqrt hx (by positivity)];linarith [sq_nonneg u]

/-- Coupled Dirac matrix in a nonzero chiral singular-value plane,
not just a presumed pair of cancelling frequencies. -/
def block (u x:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![x,u;u,-x]
theorem charpoly (u x:ℝ):(block u x).charpoly=Polynomial.X^2-Polynomial.C (u^2+x^2):=by
  rw [block,Matrix.charpoly_fin_two,Matrix.trace_fin_two_of,Matrix.det_fin_two_of]
  simp only [add_neg_cancel,map_zero,zero_mul,sub_zero,mul_neg,map_sub,map_neg,map_mul,map_add,map_pow];ring
theorem roots (u x a:ℝ):((block u x).charpoly).IsRoot a↔a=energy u x ∨ a= -energy u x:=by
  rw [charpoly,Polynomial.IsRoot];simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero,←sq_energy,sq_eq_sq_iff_eq_or_eq_neg]

theorem split_bound {u x p q:ℝ} (hu:0<u) (hx:0<x) (hp:0≤p) (hq:0≤q):
    (1/energy u x)^(p+q)≤(1/u)^p*(1/x)^q:=by
  have eu:=energy_ge_left (x:=x) hu.le;have ex:=energy_ge_right (u:=u) hx.le;have ep:=hu.trans_le eu
  rw [Real.rpow_add (one_div_pos.mpr ep)]
  exact mul_le_mul (Real.rpow_le_rpow (one_div_nonneg.mpr ep.le) (one_div_le_one_div_of_le hu eu) hp)
    (Real.rpow_le_rpow (one_div_nonneg.mpr ep.le) (one_div_le_one_div_of_le hx ex) hq)
    (Real.rpow_nonneg (one_div_nonneg.mpr ep.le) _) (Real.rpow_nonneg (one_div_nonneg.mpr hu.le) _)

structure Data (ι:Type*) where
  mass:ι→ℝ
  pos:∀i,0<mass i
  summable:∀p:ℝ,4<p→Summable (fun i=>(1/mass i)^p)
  zPlus:ℕ
  zMinus:ℕ
variable {ι:Type*} (A:Data ι)
def chiralIndex:ℤ:=(A.zPlus:ℤ)-A.zMinus
def mode (R:ℝ) (d:ℕ):ℝ:=RPSevenMellinSum.mass d/R
def pairedAbs (k:ℕ) [NeZero k] (t:ℤ) (R x:ℝ) (z:ι×ℕ):ℝ:=
    2*(sumN k t z.2:ℝ)*(1/energy (A.mass z.1) (mode R z.2))^x
def zeroAbs (k:ℕ) [NeZero k] (t:ℤ) (R x:ℝ) (d:ℕ):ℝ:=
    ((A.zPlus:ℝ)+A.zMinus)*(sumN k t d:ℝ)*(R/RPSevenMellinSum.mass d)^x

theorem massive_absolute (k:ℕ) [NeZero k] (t:ℤ) {R x:ℝ} (hr:0<R) (hx:11<x):Summable (pairedAbs A k t R x):=by
  let p:ℝ:=4+(x-11)/2;let q:ℝ:=7+(x-11)/2
  have hp:4<p:=by dsimp [p];linarith
  have hq:7<q:=by dsimp [q];linarith
  have pq:p+q=x:=by dsimp [p,q];ring
  have e:=((A.summable p hp).mul_of_nonneg (KKProductAbsolute.internal k t hr hq) (fun i=>Real.rpow_nonneg (one_div_nonneg.mpr (A.pos i).le) _) (fun d=>mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (div_nonneg hr.le (mass_pos d).le) _))).mul_left 2
  apply e.of_nonneg_of_le
  · intro z;unfold pairedAbs;exact mul_nonneg (by positivity) (Real.rpow_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) _)
  · rintro ⟨i,d⟩
    have est:=split_bound (A.pos i) (div_pos (mass_pos d) hr) (by linarith:0≤p) (by linarith:0≤q)
    rw [pq,one_div (RPSevenMellinSum.mass d/R),inv_div] at est
    change 2*(sumN k t d:ℝ)*(1/energy (A.mass i) (mode R d))^x ≤2*((1/A.mass i)^p*((sumN k t d:ℝ)*(R/RPSevenMellinSum.mass d)^q))
    calc
      _ ≤2*(sumN k t d:ℝ)*((1/A.mass i)^p*(R/RPSevenMellinSum.mass d)^q):=mul_le_mul_of_nonneg_left est (by positivity)
      _ =_:=by ring

theorem zero_absolute (k:ℕ) [NeZero k] (t:ℤ) {R x:ℝ} (hr:0<R) (hx:7<x):Summable (zeroAbs A k t R x):=by
  convert (KKProductAbsolute.internal k t hr hx).mul_left ((A.zPlus:ℝ)+A.zMinus) using 1;funext d;unfold zeroAbs;ring

def pairedTerm (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ) (z:ι×ℕ):ℂ:=
  let a:=energy (A.mass z.1) (mode R z.2)
  (sumN k t z.2:ℂ)*(weight s a+weight s (-a))
def zeroTerm (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ) (d:ℕ):ℂ:=
  (count k t (d,false):ℂ)*((A.zPlus:ℂ)*weight s (mode R d)+(A.zMinus:ℂ)*weight s (-mode R d))+
  (count k t (d,true):ℂ)*((A.zPlus:ℂ)*weight s (-mode R d)+(A.zMinus:ℂ)*weight s (mode R d))
def productEta (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ):ℂ:=(chiralIndex A:ℂ)*LensEtaImages.eta k t R s

theorem paired_norms (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hr:0<R) (s:ℂ) (z:ι×ℕ):
    (sumN k t z.2:ℝ)*(‖weight s (energy (A.mass z.1) (mode R z.2))‖+‖weight s (-energy (A.mass z.1) (mode R z.2))‖)=pairedAbs A k t R s.re z:=by
  have h:0<energy (A.mass z.1) (mode R z.2):=(A.pos z.1).trans_le (energy_ge_left (A.pos z.1).le)
  rw [norm_weight s h.ne',norm_weight s (neg_ne_zero.mpr h.ne'),abs_neg,abs_of_pos h];unfold pairedAbs;ring
theorem zero_norms (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hr:0<R) (s:ℂ) (d:ℕ):
    (count k t (d,false):ℝ)*((A.zPlus:ℝ)*‖weight s (mode R d)‖+(A.zMinus:ℝ)*‖weight s (-mode R d)‖)+
    (count k t (d,true):ℝ)*((A.zPlus:ℝ)*‖weight s (-mode R d)‖+(A.zMinus:ℝ)*‖weight s (mode R d)‖)=zeroAbs A k t R s.re d:=by
  have h:0<mode R d:=div_pos (mass_pos d) hr
  rw [norm_weight s h.ne',norm_weight s (neg_ne_zero.mpr h.ne'),abs_neg,abs_of_pos h];unfold zeroAbs sumN mode;push_cast;rw [one_div,inv_div];ring

theorem mass_pair (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ) (z:ι×ℕ):pairedTerm A k t R s z=0:=by simp [pairedTerm,odd]
theorem zero_sum (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R) {s:ℂ} (hs:7<s.re):
    HasSum (zeroTerm A k t R s) (productEta A k t R s):=by
  have H:=(LensEtaImages.dirichlet k t h hs).mul_left (chiralIndex A:ℂ)
  apply H.congr_fun;intro d;unfold zeroTerm LensEtaImages.actual
  have he:0<mode R d:=div_pos (mass_pos d) h
  have pos:weight s (mode R d)=((R:ℂ)/(RPSevenMellinSum.mass d:ℂ))^s:=by
    rw [weight,if_pos he,one_mul,abs_of_pos he];congr 1;unfold mode;rw [one_div,inv_div];push_cast;rfl
  rw [odd,pos,LensDiracSpectrum.multiplicity k t R h.ne',LensDiracSpectrum.multiplicity k t R h.ne'];unfold chiralIndex;push_cast;ring

/-- Joint 4+7 dimensional convergence first, then cancellation. The
external input is its actual positive chiral doublet spectrum (with
multiplicity), finite chiral kernels and four-dimensional Weyl growth. -/
theorem full_series (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R) {s:ℂ} (hs:11<s.re):
    HasSum (Sum.elim (zeroTerm A k t R s) (pairedTerm A k t R s)) (productEta A k t R s)
    ∧ Summable (Sum.elim (zeroAbs A k t R s.re) (pairedAbs A k t R s.re)):=by
  constructor
  · have z:HasSum (pairedTerm A k t R s) 0:=by simp_rw [show pairedTerm A k t R s=fun _=>0 from funext (mass_pair A k t R s)];exact hasSum_zero
    simpa only [add_zero] using (HasSum.sum (f:=Sum.elim (zeroTerm A k t R s) (pairedTerm A k t R s)) (zero_sum A k t h (by linarith)) z)
  · exact Summable.sum _ (zero_absolute A k t h (by linarith)) (massive_absolute A k t h hs)
theorem analytic (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R) {s:ℂ} (hs:-1<s.re):
    DifferentiableAt ℂ (productEta A k t R) s:=(LensEtaImages.analytic k t h hs).const_mul _
theorem phase (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):
    Complex.exp (-Complex.I*(Real.pi:ℂ)*productEta A k t R 0/2)=(LensParityPhase.phase k t R)^(chiralIndex A):=by
  rw [productEta,LensParityPhase.phase,←Complex.exp_int_mul];congr 1;ring

end AdS4CFT3.CompactFourKK
#print axioms AdS4CFT3.CompactFourKK.roots
#print axioms AdS4CFT3.CompactFourKK.full_series
#print axioms AdS4CFT3.CompactFourKK.phase
