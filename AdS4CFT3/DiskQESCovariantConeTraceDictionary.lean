import AdS4CFT3.DiskQESCovariantConeDirichlet
import AdS4CFT3.DiskQESCovariantPoissonRim
import AdS4CFT3.DiskQESCovariantRegulatedFamily

/-!
# General positive C¹,¹ vacuum light-cone cuts in AdS₄

An arbitrary strictly positive, bounded, periodic inverse radius is
extended by the explicitly normalized finite-cut kernel. Interior
transverse stationarity follows from the two normal variations, not
from null isometry alone. The Lipschitz derivative ensures an O(t²)
trace, and the actual {z≥ε} area (allowing multiple radial crossings)
has a shape-independent finite term with the physical perimeter.
Global HRT admissibility/maximin and any finite-G bulk entropy are
distinct physical questions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel
open Covariant

def stereographic (t : ℝ) := t/(1+lat t)

theorem covers_depth {t : ℝ} (T : t∈Ioc (0:ℝ) 1) :
    stereographic t∈Ioc (0:ℝ) 1 ∧ depth (stereographic t)=t := by
  have h : t^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (show 0≤1+t by linarith only [T.1])]
  have a : 0≤lat t := sqrt_nonneg _
  have w : lat t^2=1-t^2 := sq_sqrt (sub_nonneg.mpr h)
  have m : 0<1+lat t := by linarith only [a]
  have P : 0<stereographic t := div_pos T.1 m
  have Q : stereographic t≤1 := (div_le_one m).mpr (by linarith only [T.2,a])
  refine ⟨⟨P,Q⟩,?_⟩; unfold depth
  apply (div_eq_iff (show 1+stereographic t^2≠0 by positivity)).mpr
  unfold stereographic; field_simp [m.ne']
  linear_combination (norm:=ring_nf) -t*w

theorem seam_periodic (q : ℝ) {b : ℝ→ℝ} (P : Function.Periodic b (2*π)) (φ : ℝ) :
    Function.Periodic (fun θ=>K q θ*b (φ+θ)) (2*π) := by
  intro θ
  have e : K q (θ+2*π)=K q θ := by unfold K; rw [cos_add_two_pi]
  change K q (θ+2*π)*b (φ+(θ+2*π))=K q θ*b (φ+θ)
  rw [e,←add_assoc φ θ (2*π),P (φ+θ)]

theorem angular_seam_shift {h : ℝ→ℝ} (P : Function.Periodic h (2*π)) (φ : ℝ) :
    (∫x in -π..π,h (x + -φ))=∫x in -π..π,h x := by
  have C:=intervalIntegral.integral_comp_add_right (a:= -π) (b:=π) h (-φ)
  have E:=P.intervalIntegral_add_eq (-π-φ) (-π)
  rw [show -π-φ+2*π=π-φ by ring,show -π+2*π=π by ring] at E
  exact C.trans (by simpa only [sub_eq_add_neg] using E)

theorem seam_translation {q : ℝ} (Q : q∈Ioc (0:ℝ) 1) {b : ℝ→ℝ} (period : Function.Periodic b (2*π)) (φ : ℝ) :
    extension b (depth q) φ=extend q b φ := by
  let h:ℝ→ℝ:=fun θ=>K q θ*b (φ+θ)
  have shift (x:ℝ) : bulk (depth q) (φ-x)*b x=h (x+(-φ)) := by
    change bulk (depth q) (φ-x)*b x=K q (x+ -φ)*b (φ+(x+ -φ))
    rw [←metric_kernel Q (φ-x),show φ+(x+(-φ))=x by ring]
    have e : K q (φ-x)=K q (x+ -φ) := by
      unfold K; rw [show φ-x= -(x+ -φ) by ring,cos_neg]
    rw [e]
  have H : (∫y in -π..π,bulk (depth q) (φ-y)*b y)=(∫y in -π..π,h (y+ -φ)) :=
    intervalIntegral.integral_congr (fun x _=>shift x)
  exact congrArg (fun v:ℝ=>v/(2*π)) (H.trans (angular_seam_shift (h:=h) (seam_periodic q period φ) φ))

theorem family_regular_measurable {b : ℝ→ℝ} (B : Measurable b) :
    Measurable (fun q:ℝ×ℝ=>extension b q.2 q.1) := by
  let f:=fun z:(ℝ×ℝ)×ℝ=>bulk z.1.2 (z.1.1-z.2)*b z.2
  have M : Measurable f := by unfold f bulk denom lat; fun_prop
  have I:=M.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (-π) π))
  unfold extension average; simp_rw [intervalIntegral.integral_of_le (show -π≤π by linarith only [pi_pos])]
  exact I.measurable.div_const _

structure RegularRim where
  invR : ℝ→ℝ
  slope : ℝ→ℝ
  lower : ℝ
  upper : ℝ
  curvature : ℝ
  positive : 0<lower
  range : ∀φ,invR φ∈Icc lower upper
  period : Function.Periodic invR (2*π)
  jet : ∀φ,HasDerivAt invR (slope φ) φ
  nonnegative : 0≤curvature
  lip : ∀x y,|slope x-slope y|≤curvature*|x-y|

theorem RegularRim.continuous (b : RegularRim) : Continuous b.invR :=
  continuous_iff_continuousAt.mpr fun φ=>(b.jet φ).continuousAt

theorem physical_trace (b : RegularRim) (φ : ℝ) :
    RoughCutoff.Trace (fun t=>extension b.invR t φ) (b.invR φ) b.lower b.upper (b.curvature*π^2/2) where
  lower_pos:=b.positive
  rim:=b.range φ
  curvature:=div_nonneg (mul_nonneg b.nonnegative (sq_nonneg _)) zero_le_two
  val:=by
    intro t T; obtain ⟨Q,E⟩:=covers_depth T
    rw [←E,seam_translation Q b.period]
    exact bounded_extension Q b.continuous b.range φ
  error:=by
    intro t T; obtain ⟨Q,E⟩:=covers_depth T
    rw [←E,seam_translation Q b.period]
    exact quadratic_trace Q b.jet b.nonnegative b.lip φ

theorem positive_shape (b : RegularRim) {t : ℝ} (T : t∈Ioc (0:ℝ) 1) (φ : ℝ) : 0<extension b.invR t φ :=
  b.positive.trans_le ((physical_trace b φ).val t T).1

theorem C11_vacuum_cone (b : RegularRim) :
    (∀t∈Ioo (0:ℝ) 1,∀φ,transverseEuler (extension b.invR) t φ=0) ∧
    Tendsto (fun p=>RoughCutoff.familyArea p (fun φ t=>extension b.invR t φ)-RoughCutoff.reducedPerimeter b.invR/p)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π)) := by
  refine ⟨fun _ T φ=>extension_extremal b.continuous T φ,?_⟩
  exact RoughCutoff.true_finite_area (family_regular_measurable b.continuous.measurable)
    b.continuous.measurable (physical_trace b)

#print axioms C11_vacuum_cone
#print axioms positive_shape
end AdS4CFT3.DiskQES.ConeKernel
