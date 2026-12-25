import AdS4CFT3.DiskQESCovariantRadialSmallSlopes
import AdS4CFT3.DiskQESAngularRadialFeedbackSourceNorm

/-! # Closed-interval physical integral maps for the coupled radial BVP

The UV primitive and normalized axis tail integral act on the
literal continuous radial chart. The latter is written as the
mean over a rescaled unit interval, so it is continuous even
at the degenerate axis t=1, with its true unnormalized tail
identity. Both maps retain genuine interval integration; the
prefix norm estimate uses the physical t² weight.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def radialClosedPrefix (f : RadialClosedHeight):RadialClosedHeight :=
  ⟨fun t=>∫s in 0..(t:ℝ),radialClosedHeightExtension f s,
    (intervalIntegral.continuous_primitive (μ:=volume) (fun a b=>
      (radial_closed_height_extension_continuous f).intervalIntegrable a b) 0).comp continuous_subtype_val⟩

def radialClosedTailAverage (f : RadialClosedHeight):RadialClosedHeight :=
  ⟨fun t=>∫s in (0:ℝ)..1,radialClosedHeightExtension f ((1-(t:ℝ))*s+t),
    by
      have G:Continuous (fun p:RadialClosedChart×ℝ=>radialClosedHeightExtension f ((1-(p.1:ℝ))*p.2+p.1)):=
        (radial_closed_height_extension_continuous f).comp (by fun_prop)
      have P:=continuous_parametric_integral_of_continuous (μ:=volume)
        (f:=fun t:RadialClosedChart=>fun s:ℝ=>radialClosedHeightExtension f ((1-(t:ℝ))*s+t)) G (isCompact_Icc (a:=(0:ℝ)) (b:=1))
      simpa only [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (zero_le_one: (0:ℝ)≤1)] using P⟩

theorem radial_closed_tail_identity (f : RadialClosedHeight) (t : RadialClosedChart):
    (1-(t:ℝ))*radialClosedTailAverage f t=∫s in (t:ℝ)..1,radialClosedHeightExtension f s := by
  change (1-(t:ℝ))*(∫s in (0:ℝ)..1,radialClosedHeightExtension f ((1-(t:ℝ))*s+t))=_
  have E:=intervalIntegral.smul_integral_comp_mul_add
    (f:=radialClosedHeightExtension f) (a:=(0:ℝ)) (b:=1) (1-(t:ℝ)) (t:ℝ)
  simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] using E

theorem radial_closed_tail_sub (f g : RadialClosedHeight):
    radialClosedTailAverage (f-g)=radialClosedTailAverage f-radialClosedTailAverage g := by
  ext t
  change (∫s in (0:ℝ)..1,radialClosedHeightExtension (f-g) ((1-(t:ℝ))*s+t)) =
    (∫s in (0:ℝ)..1,radialClosedHeightExtension f ((1-(t:ℝ))*s+t))-
      ∫s in (0:ℝ)..1,radialClosedHeightExtension g ((1-(t:ℝ))*s+t)
  simp only [radial_closed_height_extension_sub]
  exact intervalIntegral.integral_sub
    (((radial_closed_height_extension_continuous f).comp (by fun_prop)).intervalIntegrable _ _)
    (((radial_closed_height_extension_continuous g).comp (by fun_prop)).intervalIntegrable _ _)

theorem radial_closed_prefix_sub (f g : RadialClosedHeight):
    radialClosedPrefix (f-g)=radialClosedPrefix f-radialClosedPrefix g := by
  ext t
  change (∫s in 0..(t:ℝ),radialClosedHeightExtension (f-g) s)=
    (∫s in 0..(t:ℝ),radialClosedHeightExtension f s)-∫s in 0..(t:ℝ),radialClosedHeightExtension g s
  simp only [radial_closed_height_extension_sub]
  exact intervalIntegral.integral_sub ((radial_closed_height_extension_continuous f).intervalIntegrable _ _)
    ((radial_closed_height_extension_continuous g).intervalIntegrable _ _)

theorem radial_closed_tail_norm_le (f : RadialClosedHeight):
    ‖radialClosedTailAverage f‖≤‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  simpa only [radialClosedTailAverage,ContinuousMap.coe_mk,sub_zero,Real.norm_eq_abs,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (C:=‖f‖)
      (f:=fun s=>radialClosedHeightExtension f ((1-(t:ℝ))*s+t))
      (fun s _=>radial_closed_height_extension_bound f _))

theorem radial_closed_prefix_weight_bound (f : RadialClosedHeight) {M : ℝ} (M0 : 0≤M)
    (F : ∀t:RadialClosedChart,|f t|≤M*(t:ℝ)^2):
    ‖radialClosedPrefix f‖≤M/3 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have T:t.val∈Icc (0:ℝ) 1:=t.2
  have C:=radial_closed_height_extension_continuous f
  have E:∀s∈Icc (0:ℝ) t.val,‖radialClosedHeightExtension f s‖≤M*s^2:=by
    intro s S
    have S0:s∈Icc (0:ℝ) 1:=⟨S.1,S.2.trans T.2⟩
    rw [radial_closed_height_extension_eq f S0,Real.norm_eq_abs]
    exact F ⟨s,S0⟩
  have V:=intervalIntegral.integral_mono_on (μ:=volume) T.1 (C.norm.intervalIntegrable 0 t.val)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 t.val) E
  change ‖∫s in (0:ℝ)..t.val,radialClosedHeightExtension f s‖≤M/3
  apply (intervalIntegral.norm_integral_le_integral_norm T.1).trans (V.trans ?_)
  change (∫s:ℝ in 0..(t:ℝ),M*s^2)≤M/3
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  have B:t.val^3≤1:=by simpa using pow_le_pow_left₀ T.1 T.2 3
  nlinarith only [mul_le_mul_of_nonneg_left B M0]

#print axioms radial_closed_tail_identity
#print axioms radial_closed_prefix_weight_bound
end AdS4CFT3.DiskQES.Covariant
