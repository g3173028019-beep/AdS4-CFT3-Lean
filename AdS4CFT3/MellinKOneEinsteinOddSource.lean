import AdS4CFT3.MellinKOneOddMixedSources
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# The Einstein [0040] crossed odd-twist cut in unorbifolded ABJM

ACR, arXiv:2207.11138v3, ancillary `DDRR0040Anom`. Its literal
notebook cell prints a common `8192/(9 π^4)` outside the odd dDisc.
We keep the two normalizations separate; the degree-three shape,
threshold, sign, lightcone order, and factor two do not depend on a
choice between them. This is *not* the degree-six R|R⁴ source.
-/
namespace AdS4CFT3.MellinKOneEinsteinOddSource
open Real Filter Finset
open scoped Topology
open MellinKOneOddMixedSources (coordinate)
open MellinOddKKHalfSpinProjection (polynomial)
noncomputable section

def Q (v:ℝ):ℝ:=2520+v*(8505+v*(7700+877*v))
def coeff : Fin 4→ℚ:=![2520,16065,32270,19602]
def common:ℝ:=8192/(9*π^4)
def reduced (u v:ℝ):ℝ:= -48*sqrt v*Q v*u^3/(π*(1-v)^6*sqrt (1-v))
def notebook (u v:ℝ):ℝ:=common*reduced u v
def slice (z:ℝ):ℝ:= -48*sqrt (1-z)*Q (1-z)/(π*z^3*sqrt z)

/-- The ancillary factor is not one and is positive. A failure of
absolute normalization is different from a wrong sign. -/
theorem common_large:1<common:=by
  unfold common
  rw [lt_div_iff₀ (by positivity)]
  have upper:π^4<(4:ℝ)^4:=pow_lt_pow_left₀ Real.pi_lt_four pi_nonneg (by decide)
  norm_num at upper
  linarith

theorem literal_lightcone {t:ℝ} (pos:0<t):
    Tendsto (fun z:ℝ=>reduced (z*t) ((1-z)*(1-t))/z^3) (𝓝[≠] 0) (𝓝 (slice t)):=by
  let V (z:ℝ):=(1-z)*(1-t)
  let F (z:ℝ):= -48*sqrt (V z)*Q (V z)*t^3/(π*(1-V z)^6*sqrt (1-V z))
  have init:1-V 0=t:=by dsimp [V];ring
  have nz:π*(1-V 0)^6*sqrt (1-V 0)≠0:=by rw [init];positivity
  have ct:ContinuousAt F 0:=by unfold F V Q;fun_prop (disch:=exact nz)
  have eq:F 0=slice t:=by
    simp only [F,V,sub_zero,one_mul,sub_sub_cancel,slice]
    field_simp [pos.ne',(sqrt_pos.mpr pos).ne',pi_ne_zero] <;> ring
  rw [←eq]
  apply ct.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with z nz
  change z≠0 at nz
  dsimp only [F,V,reduced]
  rw [mul_pow]
  field_simp [nz] <;> ring

theorem notebook_lightcone {t:ℝ} (pos:0<t):
    Tendsto (fun z:ℝ=>notebook (z*t) ((1-z)*(1-t))/z^3) (𝓝[≠] 0) (𝓝 (common*slice t)):=by
  simpa only [notebook,mul_div_assoc] using (literal_lightcone pos).const_mul common

theorem polarized {x:ℝ} (pos:0≤x):
    (1+x)^3*Q (x/(1+x))=polynomial coeff x:=by
  unfold polynomial
  rw [Fin.sum_univ_four]
  norm_num [coeff,Q]
  field_simp [show 1+x≠0 by positivity] <;> ring

theorem coordinate_source {x:ℝ} (pos:0<x):
    slice (coordinate x)=(-48/π)*(sqrt x*polynomial coeff x):=by
  have p:0<1+x:=by positivity
  have z:0<coordinate x:=by unfold coordinate;positivity
  have v:1-coordinate x=x*coordinate x:=by unfold coordinate;field_simp;ring
  have v':x*coordinate x=x/(1+x):=by unfold coordinate;ring
  rw [slice,v,sqrt_mul pos.le,v',←polarized pos.le]
  unfold coordinate
  rw [div_pow,one_pow]
  field_simp [p.ne',pi_ne_zero,(sqrt_pos.mpr z).ne'] <;> ring

/-- Distinct threshold powers, despite similar SL₂ inversion maps:
the pure-gravity odd logarithmic cut has tilting polynomial degree
three, whereas the mixed R|R⁴ logarithmic cut has degree six. -/
theorem distinction:coeff 0=2520 ∧ coeff 3=19602 ∧
    MellinKOneOddMixedSources.monoms .anomalous 0=11025 ∧
    MellinKOneOddMixedSources.monoms .anomalous 6=77488125:=by decide +kernel
#print axioms coordinate_source
end
end AdS4CFT3.MellinKOneEinsteinOddSource
