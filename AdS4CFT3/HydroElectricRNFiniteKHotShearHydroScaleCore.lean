import AdS4CFT3.HydroElectricRNFiniteKDeformedPotential
import Mathlib.Analysis.Complex.Basic
/-!
# Exact limit arithmetic of the joint charged shear source

The physical Wronskian dictates this source factorization.
Here the complex limit arithmetic is kept separate from
the large radial definitions, preventing proof simplifiers
from repeatedly unfolding their fixed points. The physical
module supplies the actual limiting moments and equality.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro

def shearD (a:ℝ):ℝ:=1/c0 a
lemma shearD_pos {a:ℝ} (ha:0≤a):0<shearD a:=by unfold shearD c0;positivity

lemma shear_source_limit_coeff {a:ℝ} (ha:0≤a) (ell:ℂ):
    2*ell*(1-1/((0:ℂ)+2))+1/((1:ℂ)+2)-
      (4*(a:ℂ)/(c0 a:ℂ))*(1/((2:ℂ)+2))=ell+(shearD a:ℂ):=by
  have C:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  unfold shearD
  push_cast
  field_simp [C]
  unfold c0
  push_cast
  ring

theorem shear_scaled_source_of_moments {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a)
    {K:ι→ℝ} {s R U M0 M1 M2:ι→ℂ} {ell:ℂ}
    (KP:∀ᶠ i in l,0<K i) (RN:∀ᶠ i in l,R i≠0)
    (ratio:Tendsto (fun i=>s i/(K i:ℂ)) l (𝓝 ell))
    (A:Tendsto M0 l (𝓝 (1/((0:ℂ)+2))))
    (B:Tendsto M1 l (𝓝 (1/((1:ℂ)+2))))
    (C:Tendsto M2 l (𝓝 (1/((2:ℂ)+2))))
    (r:Tendsto R l (𝓝 (c0 a:ℂ)))
    (eq:∀ᶠ i in l,U i=2*s i*(1-M0 i)+(K i:ℂ)*M1 i-
      (4*(a:ℂ)*(K i:ℂ)/R i)*M2 i):
    Tendsto (fun i=>U i/(K i:ℂ)) l (𝓝 (ell+(shearD a:ℂ))):=by
  have c0nz:(c0 a:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold c0;linarith)
  have D:Tendsto (fun i=>4*(a:ℂ)/R i) l (𝓝 (4*(a:ℂ)/(c0 a:ℂ))):=
    tendsto_const_nhds.div r c0nz
  have A':Tendsto (fun i=>1-M0 i) l (𝓝 (1-1/((0:ℂ)+2))):=tendsto_const_nhds.sub A
  have T: Tendsto (fun i=>2*(s i/(K i:ℂ))*(1-M0 i)+M1 i-
    (4*(a:ℂ)/R i)*M2 i) l
      (𝓝 (2*ell*(1-1/((0:ℂ)+2))+1/((1:ℂ)+2)-
        (4*(a:ℂ)/(c0 a:ℂ))*(1/((2:ℂ)+2)))):=
    (((ratio.const_mul 2).mul A').add B).sub (D.mul C)
  rw [shear_source_limit_coeff ha ell] at T
  apply T.congr'
  filter_upwards [KP,RN,eq] with i I RN E
  have K0:(K i:ℂ)≠0:=ofReal_ne_zero.mpr I.ne'
  rw [E]
  field_simp [K0,RN] <;>ring

theorem shear_scaled_green_of_source {ι:Type*} {l:Filter ι} {K:ι→ℝ}
    {s U D:ι→ℂ} {h:ℂ} (hn:h≠0)
    (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0))
    (KP:∀ᶠ i in l,0<K i) (UN:∀ᶠ i in l,U i≠0)
    (A:Tendsto (fun i=>U i/(K i:ℂ)) l (𝓝 h))
    (B:Tendsto D l (𝓝 1)):
    Tendsto (fun i=>(K i:ℂ)*(D i/U i-s i)) l (𝓝 (1/h)):=by
  have Kc:Tendsto (fun i=>(K i:ℂ)) l (𝓝 0):=by
    simpa only [ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp KL
  have T: Tendsto (fun i=>D i/(U i/(K i:ℂ))-(K i:ℂ)*s i) l (𝓝 (1/h)):=by
    simpa only [zero_mul,sub_zero,Pi.div_apply,Pi.mul_apply] using (B.div A hn).sub (Kc.mul SL)
  apply T.congr'
  filter_upwards [KP,UN] with i Ki Ui
  have K0:(K i:ℂ)≠0:=ofReal_ne_zero.mpr Ki.ne'
  field_simp [Ui,K0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
