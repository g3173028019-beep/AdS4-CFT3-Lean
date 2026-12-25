import AdS4CFT3.MellinProtectedAllTaylorBarnes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# Actual derivatives of the projected Barnes correlators

Replacing V by 1−w is harmless only after controlling differentiation
of the noncompact vertical Gamma integral. At each order the derivative
is bounded on any sufficiently small interval by a constant times
an *actual* shifted Gamma-pair profile. Thus all Taylor probes used to
separate short multiplets are derivatives of the same original
amplitude, not a moment ansatz or analytic continuation in spin.
-/
namespace AdS4CFT3.MellinProtectedLightconeTaylorProbe
open Real MeasureTheory Set Filter
open scoped Topology
open MellinProtectedMixedPrimaryResidues (Channel shape)
open MellinProtectedScalarBarnesMoments (y shifted)
open MellinProtectedAllTaylorBarnes (integrand value)
noncomputable section

def exponent (n:ℕ) (ξ:ℝ):ℂ:=-(y ξ+(n:ℂ))
def strip (s:Channel) (n:ℕ) (w ξ:ℝ):ℂ:=
  ((1-w:ℝ):ℂ)^exponent n ξ*integrand s n ξ
def coeff (s:Channel) (n:ℕ) (w:ℝ):ℂ:=∫ξ,strip s n w ξ
def original (s:Channel):ℝ→ℂ:=coeff s 0

theorem exp_re (n:ℕ) (ξ:ℝ):(exponent n ξ).re=-(1/2+(n:ℝ)):=by
  simp [exponent,Complex.add_re,MellinProtectedAllTaylorBarnes.line_re]

theorem norm_strip (s:Channel) (n:ℕ) {w:ℝ} (hw:w<1) (ξ:ℝ):
    ‖strip s n w ξ‖=(1-w)^(-(1/2+(n:ℝ)))*‖integrand s n ξ‖:=by
  rw [strip,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hw),exp_re]

theorem meas (s:Channel) (n:ℕ) {w:ℝ} (hw:w<1):AEStronglyMeasurable (strip s n w) volume:=by
  have nz:((1-w:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sub_pos.mpr hw).ne'
  have C:Continuous (fun ξ:ℝ=>exponent n ξ):=by unfold exponent y;fun_prop
  have D:Continuous (fun ξ:ℝ=>((1-w:ℝ):ℂ)^exponent n ξ):=
    continuous_iff_continuousAt.mpr (fun x=>(Complex.continuousAt_const_cpow nz).comp C.continuousAt)
  exact D.aestronglyMeasurable.mul (MellinProtectedAllTaylorBarnes.absolute s n).aestronglyMeasurable

theorem absolute (s:Channel) (n:ℕ) {w:ℝ} (hw:w<1):Integrable (strip s n w):=by
  apply ((MellinProtectedAllTaylorBarnes.absolute s n).norm.const_mul ((1-w)^(-(1/2+(n:ℝ))))).mono' (meas s n hw)
  exact .of_forall (fun ξ=>le_of_eq (norm_strip s n hw ξ))

theorem vertical_derivative (s:Channel) (n:ℕ) {w:ℝ} (hw:w<1) (ξ:ℝ):
    HasDerivAt (fun z=>strip s n z ξ) (strip s (n+1) w ξ) w:=by
  have nz:exponent n ξ≠0:=by
    intro H
    have R:=congrArg Complex.re H
    rw [exp_re,Complex.zero_re,neg_eq_zero] at R
    exact (show (0:ℝ)<1/2+n by positivity).ne' R
  have D:HasDerivAt (fun z:ℝ=>1-z) (-1) w:=by
    simpa only [Pi.sub_def,id_eq,zero_sub] using (hasDerivAt_const w (1:ℝ)).sub (hasDerivAt_id w)
  have A:=((Complex.hasDerivAt_ofReal_cpow_const (sub_pos.mpr hw).ne' nz).comp w D).mul_const (integrand s n ξ)
  convert! A using 1
  rw [strip,show exponent (n+1) ξ=exponent n ξ-1 by unfold exponent;push_cast;ring]
  unfold integrand
  rw [MellinProtectedAllTaylorBarnes.recur]
  unfold exponent
  ring

theorem actual_derivative (s:Channel) (n:ℕ) {w:ℝ} (hw:w<1):
    HasDerivAt (coeff s n) (coeff s (n+1) w) w:=by
  let m:ℝ:=(1+w)/2
  have hm:w<m:=by dsimp [m];linarith
  have h1:m<1:=by dsimp [m];linarith
  let C:ℝ:=(1-m)^(-(1/2+((n+1:ℕ):ℝ)))
  have I:Integrable (fun ξ=>C*‖integrand s (n+1) ξ‖):=
    (MellinProtectedAllTaylorBarnes.absolute s (n+1)).norm.const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=strip s n) (F':=strip s (n+1)) (Iio_mem_nhds hm)
    ((Iio_mem_nhds hw).mono (fun z hz=>meas s n hz)) (absolute s n hw)
    (meas s (n+1) hw)
    (.of_forall (fun ξ z hz=>by
      have hz':z<m:=hz
      rw [norm_strip s (n+1) (hz'.trans h1)]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (sub_pos.mpr h1)
        (by linarith) (by positivity)) (norm_nonneg _))) I
    (.of_forall (fun ξ z hz=>vertical_derivative s n ((show z<m from hz).trans h1) ξ))).2

theorem same_source (s:Channel) (n:ℕ):∀ w:ℝ,w<1→iteratedDeriv n (original s) w=coeff s n w:=by
  induction n with
  | zero=>intro w _;simp [original]
  | succ n ih=>
    intro w hw
    rw [iteratedDeriv_succ]
    have H:iteratedDeriv n (original s)=ᶠ[𝓝 w] coeff s n:=
      (Iio_mem_nhds hw).mono (fun w' h=>ih w' h)
    rw [H.deriv_eq,(actual_derivative s n hw).deriv]

/-- The actual derivative of the full angular inverse Mellin kernel
at crossing V=1, with factorial divided out. No bound uniform in n
is required because this is a coefficientwise OPE extraction. -/
theorem normalized (s:Channel) (n:ℕ):
    iteratedDeriv n (original s) 0/(n.factorial:ℂ)=value s n:=by
  rw [same_source s n 0 (by norm_num)]
  simp [coeff,strip,value]

#print axioms actual_derivative
#print axioms normalized
end
end AdS4CFT3.MellinProtectedLightconeTaylorProbe
