import AdS4CFT3.LensUnsignedMellin
import AdS4CFT3.SphereSevenSpinZeta
/-! The absolute spectral zeta of the true twisted seven-dimensional
geometric Dirac operator. Its zero at the origin (including all flat
twists) is proved from the actual spectrum, not postulated. -/
noncomputable section
namespace AdS4CFT3.LensUnsignedZeta
open LensUnsignedSeries LensDiracBasis LensDiracSpectrum RPSevenMellinSum
def corrZ (k:ℕ) [NeZero k] (t:ℤ):ℂ→ℂ:=SignedMellinContinuation.eta (LensUnsignedMellin.data k t)
def Z (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ):ℂ:=(R:ℂ)^s*(SphereSevenSpinZeta.sphereZ s/(k:ℂ)+2*corrZ k t s)
def actual (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (d:ℕ):ℂ:=
 (Module.finrank ℂ (eigenSpace k t R (frequency R (d,false))):ℂ)+Module.finrank ℂ (eigenSpace k t R (frequency R (d,true)))
theorem dirichlet (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hR:0<R) {s:ℂ} (hs:7<s.re):HasSum
    (fun d:ℕ=>actual k t R d*((R:ℂ)/(mass d:ℂ))^s) (Z k t R s):=by
  have a:=SphereSevenSpinZeta.series hs;have e:=SignedMellinContinuation.dirichlet (LensUnsignedMellin.data k t) hs
  have H:=((a.mul_left (1/(k:ℂ))).add (e.mul_left 2)).mul_left ((R:ℂ)^s)
  convert H using 1
  · funext d;rw [actual,multiplicity k t R hR.ne',multiplicity k t R hR.ne',show (R:ℂ)/(mass d:ℂ)=(R:ℂ)*(1/(mass d:ℂ)) by ring,Complex.ofReal_mul_cpow hR.le]
    change _=(R:ℂ)^s*((1/(k:ℂ))*(model d*(1/(mass d:ℂ))^s)+2*(correction k t d*(1/(mass d:ℂ))^s))
    unfold correction sumN;push_cast;ring
  · unfold Z corrZ;ring
theorem regular (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hR:0<R) {s:ℂ} (hs:-1<s.re)
    (h1:s≠1) (h3:s≠3) (h5:s≠5) (h7:s≠7):DifferentiableAt ℂ (Z k t R) s:=by
  have a:=(SphereSevenSpinZeta.regular h1 h3 h5 h7).div_const (k:ℂ)
  have b:=(SignedMellinContinuation.regular (LensUnsignedMellin.data k t) hs).const_mul (2:ℂ)
  exact (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hR.ne'))).mul (a.add b)
theorem zero (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):Z k t R 0=0:=by
  rw [Z,corrZ,SphereSevenSpinZeta.zero,SignedMellinContinuation.zero]
  change (R:ℂ)^(0:ℂ)*(0/(k:ℂ)+2*LensUnsignedMellin.kernel k t 0)=_;simp [LensUnsignedMellin.at_zero]

end AdS4CFT3.LensUnsignedZeta
#print axioms AdS4CFT3.LensUnsignedZeta.dirichlet
#print axioms AdS4CFT3.LensUnsignedZeta.zero
