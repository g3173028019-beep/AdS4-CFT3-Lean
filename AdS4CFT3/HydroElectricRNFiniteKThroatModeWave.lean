import AdS4CFT3.HydroElectricRNFiniteKThroatLadder
import AdS4CFT3.HydroElectricRNFiniteKIRDimensions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Actual ingoing AdS₂ black-hole radial wave for the integral IR tower

The associated Legendre radial function is the explicit optical phase
times the exact polynomial constructed in ThroatLadder. Both
canonical first-order equations are proved. Transforming back to the
physical scaled AdS₂ radius R identifies the precise factor μ=2s/κ,
the actual lapse F₂, and the regular unit-normalized ingoing tip.
-/
noncomputable section
open Real Complex Polynomial Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatLadder

def q (z:ℝ):ℝ:=z^2-1
def logPhase (μ:ℂ) (z:ℝ):ℂ:=
  Complex.exp ((μ/2)*(Real.log (z-1)-Real.log (z+1):ℝ))
def value (μ:ℂ) (l:ℕ) (z:ℝ):ℂ:=(normalized μ l).eval (z:ℂ)
def valueD (μ:ℂ) (l:ℕ) (z:ℝ):ℂ:=(derivative (normalized μ l)).eval (z:ℂ)
def valueDD (μ:ℂ) (l:ℕ) (z:ℝ):ℂ:=(derivative (derivative (normalized μ l))).eval (z:ℂ)
def wave (μ:ℂ) (l:ℕ) (z:ℝ):ℂ:=logPhase μ z*value μ l z
def momentum (μ:ℂ) (l:ℕ) (z:ℝ):ℂ:=logPhase μ z*((q z:ℂ)*valueD μ l z+μ*value μ l z)

lemma q_positive {z:ℝ} (Z:1<z):0<q z:=by unfold q;nlinarith
lemma qD (z:ℝ):HasDerivAt q (2*z) z:=by
  unfold q;apply (((hasDerivAt_id' z).fun_pow 2).sub_const 1).congr_deriv;ring

lemma logPhaseD {z:ℝ} (Z:1<z) (μ:ℂ):
    HasDerivAt (logPhase μ) (μ/(q z:ℂ)*logPhase μ z) z:=by
  have d:HasDerivAt (fun z:ℝ=>Real.log (z-1)-Real.log (z+1)) (2/q z) z:=by
    apply ((((hasDerivAt_id' z).sub_const 1).log (sub_ne_zero.mpr Z.ne')).fun_sub
      (((hasDerivAt_id' z).add_const 1).log (by linarith: z+1≠0))).congr_deriv
    unfold q;field_simp [sub_ne_zero.mpr Z.ne',(show z+1≠0 by linarith),show z^2-1≠0 by nlinarith] <;>ring
  apply (((d.ofReal_comp).const_mul (μ/2)).cexp).congr_deriv
  unfold logPhase;push_cast;ring

lemma value_deriv (μ:ℂ) (l:ℕ) (z:ℝ):
    HasDerivAt (value μ l) (valueD μ l z) z:=(normalized μ l).hasDerivAt (z:ℂ) |>.comp_ofReal
lemma value_second (μ:ℂ) (l:ℕ) (z:ℝ):
    HasDerivAt (valueD μ l) (valueDD μ l z) z:=(derivative (normalized μ l)).hasDerivAt (z:ℂ) |>.comp_ofReal

theorem reduced_legendre (μ:ℂ) (l:ℕ) (z:ℝ):
    (q z:ℂ)*valueDD μ l z+2*((z:ℂ)+μ)*valueD μ l z-eigen l*value μ l z=0:=by
  have h:=congrArg (fun p:Poly=>p.eval (z:ℂ)) (normalized_solves μ l)
  simp [op,F,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub] at h
  simpa [q,value,valueD,valueDD] using h

theorem exact_legendre_wave {z:ℝ} (Z:1<z) (μ:ℂ) (l:ℕ):
    HasDerivAt (wave μ l) (momentum μ l z/(q z:ℂ)) z ∧
    HasDerivAt (momentum μ l) ((eigen l+μ^2/(q z:ℂ))*wave μ l z) z:=by
  have nz:(q z:ℂ)≠0:=ofReal_ne_zero.mpr (q_positive Z).ne'
  constructor
  · apply ((logPhaseD Z μ).fun_mul (value_deriv μ l z)).congr_deriv
    unfold momentum;field_simp [nz] <;>ring
  · apply ((logPhaseD Z μ).fun_mul (((qD z).ofReal_comp.fun_mul (value_second μ l z)).fun_add
      ((value_deriv μ l z).const_mul μ))).congr_deriv
    unfold wave;push_cast;field_simp [nz]
    linear_combination (norm:=ring) (q z:ℂ)*logPhase μ z*reduced_legendre μ l z

theorem horizon_regular_value {μ:ℂ} (M:0≤μ.re) (l:ℕ):
    value μ l 1=1 ∧ Tendsto (value μ l) (𝓝[>](1:ℝ)) (𝓝 1):=by
  have H:value μ l 1=1:=by simpa [value] using normalized_tip M l
  exact ⟨H,by rw [←H];exact (value_deriv μ l 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

def zeta (κ R:ℝ):ℝ:=1+12*R/κ
def μT (κ:ℝ) (s:ℂ):ℂ:=2*s/(κ:ℂ)
def radialWave (κ:ℝ) (s:ℂ) (l:ℕ) (R:ℝ):ℂ:=wave (μT κ s) l (zeta κ R)
def radialMomentum (κ:ℝ) (s:ℂ) (l:ℕ) (R:ℝ):ℂ:=
  (κ/2:ℝ)*momentum (μT κ s) l (zeta κ R)

lemma zetaD {κ R:ℝ} (K:κ≠0):HasDerivAt (zeta κ) (12/κ) R:=by
  apply (((hasDerivAt_id' R).const_mul 12).div_const κ |>.const_add 1).congr_deriv
  simp

lemma zeta_pos {κ R:ℝ} (K:0<κ) (H:0<R):1<zeta κ R:=by
  unfold zeta
  have p:0<12*R/κ:=by positivity
  linarith
lemma metric_zeta {κ R:ℝ} (K:κ≠0):F2 κ R=(κ^2/24)*q (zeta κ R):=by
  unfold F2 q zeta;field_simp [K] <;>ring

theorem actual_throat_wave {κ R:ℝ} (K:0<κ) (H:0<R) (s:ℂ) (l:ℕ):
    HasDerivAt (radialWave κ s l) (radialMomentum κ s l R/(F2 κ R:ℂ)) R ∧
    HasDerivAt (radialMomentum κ s l) ((s^2/(F2 κ R:ℂ)+6*eigen l)*radialWave κ s l R) R:=by
  have κ0:(κ:ℂ)≠0:=ofReal_ne_zero.mpr K.ne'
  have Z:=zeta_pos K H
  have q0:(q (zeta κ R):ℂ)≠0:=ofReal_ne_zero.mpr (q_positive Z).ne'
  obtain ⟨A,B⟩:=exact_legendre_wave Z (μT κ s) l
  have D:=zetaD K.ne' (R:=R)
  constructor
  · apply (A.scomp R D).congr_deriv
    unfold radialMomentum;rw [metric_zeta K.ne'];simp [Complex.real_smul];push_cast
    field_simp [κ0,q0] <;>ring
  · apply ((B.scomp R D).const_mul ((κ/2:ℝ):ℂ)).congr_deriv
    unfold radialWave μT;rw [metric_zeta K.ne'];simp [Complex.real_smul];push_cast
    field_simp [κ0,q0] <;>ring

theorem throat_regular_amplitude {κ:ℝ} {s:ℂ} (K:0<κ) (S:0≤s.re) (l:ℕ):
    Tendsto (fun R:ℝ=>value (μT κ s) l (zeta κ R)) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have μ0:0≤(μT κ s).re:=by
    unfold μT;rw [div_eq_mul_inv,←Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
    norm_num;positivity
  have C:Continuous (zeta κ):=by unfold zeta;fun_prop
  have z:Tendsto (zeta κ) (𝓝[>](0:ℝ)) (𝓝[>](1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have N:zeta κ 0=1:=by unfold zeta;simp
      have t:Tendsto (zeta κ) (𝓝[>](0:ℝ)) (𝓝 (zeta κ 0)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [N] at t
    · filter_upwards [self_mem_nhdsWithin] with R (R0:0<R)
      exact zeta_pos K R0
  exact (horizon_regular_value μ0 l).2.comp z

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatLadder
