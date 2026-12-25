import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
/-! # UV normalization of a convergent weighted physical moment
A convergent nonzero scalar normalization and a convergent
unscaled radial moment determine the normalized moment.
The proof uses only linearity of the interval integral and
pointwise equality on the integration interval.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

lemma normalized_weighted_integral_tendsto {X:Type*} {l:Filter X}
    {F:X→ℝ→ℂ} {U:X→ℂ} {w y:ℝ→ℂ} {z:ℂ}
    (N:z≠0) (UL:Tendsto U l (𝓝 z))
    (M:Tendsto (fun p=>∫u in (0:ℝ)..1,w u*F p u) l
      (𝓝 (∫u in (0:ℝ)..1,w u*y u)))
    (target:ℝ→ℂ) (E:EqOn (fun u=>z⁻¹*y u) target (Icc 0 1)):
    Tendsto (fun p=>∫u in (0:ℝ)..1,w u*((U p)⁻¹*F p u)) l
      (𝓝 (∫u in (0:ℝ)..1,w u*target u)):=by
  have T:= (UL.inv₀ N).mul M
  have H:z⁻¹*(∫u in (0:ℝ)..1,w u*y u)=(∫u in (0:ℝ)..1,w u*target u):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u Uu
    have U':u∈Icc (0:ℝ) 1:=by simpa only [uIcc_of_le zero_le_one] using Uu
    change z⁻¹*(w u*y u)=w u*target u
    rw [←E U']
    ring
  rw [H] at T
  apply T.congr
  intro p
  change (U p)⁻¹*(∫u in (0:ℝ)..1,w u*F p u)=_
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u Uu
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
