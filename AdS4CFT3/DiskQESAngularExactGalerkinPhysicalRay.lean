import AdS4CFT3.DiskQESAngularExactFiniteGalerkinMinimum

/-!
# A genuine bounded-slope physical trial direction supplies a Galerkin ball
Any nonzero actual physical periodic gradient with
essentially bounded scaled gradient produces a concrete
positive-radius one-dimensional trial ball satisfying
the sufficient slope hypothesis for exact nonlinear
Galerkin existence. The argument uses actual L² scaled
representatives, not pointwise manipulations of a
quotient class. This applies to bounded nonradial
physical trial graphs as well as radial graphs.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_galerkin_physical_ray_ball {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (w : periodicPhysicalClosure H P) (W : w≠0) {C r : ℝ} (C0 : 0≤C) (R : 0≤r)
    (B : ∀ᵐx ∂diskMeasure,x.1^2*((w.1 0 x)^2+(w.1 1 x)^2)≤C)
    (E : r^2*C≤‖w‖^2):
    PhysicalGalerkinScaledSlopeBall H P (Submodule.span ℝ {w}) r := by
  intro u U
  obtain ⟨c,J⟩:=Submodule.mem_span_singleton.mp u.2
  have A:‖u‖=|c| *‖w‖:=by
    change ‖u.1‖=_
    rw [←J,norm_smul,Real.norm_eq_abs]
  have Q0:=norm_pos_iff.mpr W
  have L: c^2*‖w‖^2≤r^2:=by
    have X:=(sq_le_sq₀ (norm_nonneg u) R).mpr U
    rw [A,mul_pow,sq_abs] at X
    exact X
  have L0:=mul_le_mul_of_nonneg_right L C0
  have K:c^2*C≤1:=by
    have K0:(c^2*C)*‖w‖^2≤1*‖w‖^2:=by nlinarith only [L0,E]
    exact le_of_mul_le_mul_right K0 (sq_pos_of_pos Q0)
  have J0:u.1.1=c • w.1:=congrArg Subtype.val J.symm
  rw [J0]
  filter_upwards [Lp.coeFn_smul c (w.1 0),Lp.coeFn_smul c (w.1 1),B] with x A0 A1 X
  change x.1^2*(((c • w.1 0:DiskGradientL2) x)^2+((c • w.1 1:DiskGradientL2) x)^2)≤1
  rw [A0,A1,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_pow,mul_pow]
  rw [show x.1^2*(c^2*(w.1 0 x)^2+c^2*(w.1 1 x)^2)=c^2*(x.1^2*((w.1 0 x)^2+(w.1 1 x)^2)) by ring]
  exact (mul_le_mul_of_nonneg_left X (sq_nonneg c)).trans K

theorem actual_galerkin_physical_ray_positive_radius {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (w : periodicPhysicalClosure H P) (W : w≠0) {C : ℝ} (C0 : 0≤C)
    (B : ∀ᵐx ∂diskMeasure,x.1^2*((w.1 0 x)^2+(w.1 1 x)^2)≤C):
    ∃r:ℝ,0<r ∧ PhysicalGalerkinScaledSlopeBall H P (Submodule.span ℝ {w}) r := by
  let r:=‖w‖/sqrt (1+C)
  have D:0<sqrt (1+C):=sqrt_pos.mpr (by positivity)
  have R:0<r:=div_pos (norm_pos_iff.mpr W) D
  refine ⟨r,R,actual_galerkin_physical_ray_ball H P w W C0 R.le B ?_⟩
  unfold r
  rw [div_pow,sq_sqrt (by positivity : 0≤1+C)]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0<1+C)).mpr
  nlinarith only [sq_nonneg ‖w‖]

#print axioms actual_galerkin_physical_ray_positive_radius
end AdS4CFT3.DiskQES.Angular
