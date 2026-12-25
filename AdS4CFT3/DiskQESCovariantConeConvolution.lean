import AdS4CFT3.DiskQESCovariantCompactDivergence
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Full radial and angular current differentiation of the null-cone integral
The bounded-band dominated derivative is applied separately to the
physical depth and to physical angle, with the boundary data fixed. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel

theorem integrand_continuous {F : ℝ→ℝ→ℝ} (C : Regular F) {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    {b : ℝ→ℝ} (B : Continuous b) (φ : ℝ) : Continuous (fun y=>F t (φ-y)*b y) := by
  apply continuous_iff_continuousAt.mpr; intro y
  have J : ContinuousAt (fun z:ℝ=>(t,φ-z)) y := continuousAt_const.prodMk (continuousAt_const.sub continuousAt_id)
  exact ((C t T (φ-y)).comp (f:=fun z:ℝ=>(t,φ-z)) J).mul B.continuousAt

theorem average_radial {F V : ℝ→ℝ→ℝ} (FC : Regular F) (VC : Regular V)
    (D : ∀t∈Ioo (0:ℝ) 1,∀φ,HasDerivAt (fun r=>F r φ) (V t φ) t)
    {b : ℝ→ℝ} (B : Continuous b) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun r=>average F b r φ) (average V b t φ) t := by
  unfold average
  apply HasDerivAt.div_const (d:=2*π)
  apply compact_derivative T (fun u y=>F u (φ-y)*b y) (fun u y=>V u (φ-y)*b y)
  · intro u U; exact integrand_continuous FC U B φ
  · intro u U y
    have J : ContinuousAt (fun z:ℝ×ℝ=>(z.1,φ-z.2)) (u,y) := continuousAt_fst.prodMk (continuousAt_const.sub continuousAt_snd)
    exact ((VC u U (φ-y)).comp (f:=fun z:ℝ×ℝ=>(z.1,φ-z.2)) J).mul (B.continuousAt.comp continuousAt_snd)
  · intro u U y; exact (D u U (φ-y)).mul_const (b y)

theorem average_angle {F V : ℝ→ℝ→ℝ} (FC : Regular F) (VC : Regular V)
    (D : ∀t∈Ioo (0:ℝ) 1,∀φ,HasDerivAt (F t) (V t φ) φ)
    {b : ℝ→ℝ} (B : Continuous b) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    HasDerivAt (average F b t) (average V b t φ) φ := by
  unfold average
  apply HasDerivAt.div_const (d:=2*π)
  apply compact_derivative (show φ∈Ioo (φ-1) (φ+1) by constructor <;> linarith) (fun u y=>F t (u-y)*b y) (fun u y=>V t (u-y)*b y)
  · intro u _; exact integrand_continuous FC T B u
  · intro u _ y
    have J : ContinuousAt (fun z:ℝ×ℝ=>(t,z.1-z.2)) (u,y) := continuousAt_const.prodMk (continuousAt_fst.sub continuousAt_snd)
    exact ((VC t T (u-y)).comp (f:=fun z:ℝ×ℝ=>(t,z.1-z.2)) J).mul (B.continuousAt.comp continuousAt_snd)
  · intro u _ y
    exact ((D t T (u-y)).comp_sub_const u y).mul_const (b y)

#print axioms average_radial
#print axioms average_angle
end AdS4CFT3.DiskQES.ConeKernel
