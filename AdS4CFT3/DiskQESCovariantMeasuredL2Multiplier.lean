import AdS4CFT3.DiskQESAngularWeightedGradientHilbert

/-! # Actual bounded measured coefficient multiplication on disk L²

A measurable real coefficient with genuine essentially bounded
absolute value defines a bounded continuous linear multiplier
on the actual disk L² representatives. Both the exact AE action
and the Hilbert norm bound are proved; this is the analytic
bridge needed to assemble the true variable-coefficient Jacobi
matrix, rather than treating multiplication of equivalence
classes as an uninterpreted operation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem disk_bounded_multiplier_memLp {g : ℝ×ℝ→ℝ} {C : ℝ}
    (M : Measurable g) (B : ∀ᵐx ∂diskMeasure,‖g x‖≤C) (u : DiskGradientL2):
    MemLp (fun x=>g x*u x) 2 diskMeasure := by
  apply (Lp.memLp u).of_le_mul (M.aemeasurable.mul (Lp.memLp u).aemeasurable).aestronglyMeasurable
  filter_upwards [B] with x X
  change ‖g x*u x‖≤C*‖u x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right X (norm_nonneg _)

def diskBoundedMultiplierLinear {g : ℝ×ℝ→ℝ} {C : ℝ}
    (M : Measurable g) (B : ∀ᵐx ∂diskMeasure,‖g x‖≤C):DiskGradientL2→ₗ[ℝ] DiskGradientL2 where
  toFun u:=(disk_bounded_multiplier_memLp M B u).toLp (fun x=>g x*u x)
  map_add' u v:=by
    apply Lp.ext
    let U:DiskGradientL2:=(disk_bounded_multiplier_memLp M B u).toLp (fun x=>g x*u x)
    let V:DiskGradientL2:=(disk_bounded_multiplier_memLp M B v).toLp (fun x=>g x*v x)
    filter_upwards [(disk_bounded_multiplier_memLp M B (u+v)).coeFn_toLp,
      (disk_bounded_multiplier_memLp M B u).coeFn_toLp,(disk_bounded_multiplier_memLp M B v).coeFn_toLp,
      Lp.coeFn_add u v,Lp.coeFn_add U V] with x A R S E F
    change ((disk_bounded_multiplier_memLp M B (u+v)).toLp (fun x=>g x*(u+v) x)) x=(U+V) x
    change U x=g x*u x at R
    change V x=g x*v x at S
    rw [A,F,E]
    simp only [Pi.add_apply]
    rw [R,S]
    ring
  map_smul' c u:=by
    apply Lp.ext
    let U:DiskGradientL2:=(disk_bounded_multiplier_memLp M B u).toLp (fun x=>g x*u x)
    filter_upwards [(disk_bounded_multiplier_memLp M B (c • u)).coeFn_toLp,
      (disk_bounded_multiplier_memLp M B u).coeFn_toLp,Lp.coeFn_smul c u,Lp.coeFn_smul c U] with x A R E F
    change ((disk_bounded_multiplier_memLp M B (c • u)).toLp (fun x=>g x*(c • u) x)) x=(c • U) x
    change U x=g x*u x at R
    rw [A,F,E]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [R]
    ring

theorem disk_bounded_multiplier_linear_norm {g : ℝ×ℝ→ℝ} {C : ℝ}
    (M : Measurable g) (B : ∀ᵐx ∂diskMeasure,‖g x‖≤C) (u : DiskGradientL2):
    ‖diskBoundedMultiplierLinear M B u‖≤C*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(disk_bounded_multiplier_memLp M B u).coeFn_toLp,B] with x R S
  change (diskBoundedMultiplierLinear M B u) x=g x*u x at R
  rw [R,norm_mul]
  exact mul_le_mul_of_nonneg_right S (norm_nonneg _)

def diskBoundedMultiplier {g : ℝ×ℝ→ℝ} {C : ℝ}
    (M : Measurable g) (B : ∀ᵐx ∂diskMeasure,‖g x‖≤C):DiskGradientL2→L[ℝ] DiskGradientL2 :=
  (diskBoundedMultiplierLinear M B).mkContinuous C (disk_bounded_multiplier_linear_norm M B)

theorem disk_bounded_multiplier_repr {g : ℝ×ℝ→ℝ} {C : ℝ}
    (M : Measurable g) (B : ∀ᵐx ∂diskMeasure,‖g x‖≤C) (u : DiskGradientL2):
    ((diskBoundedMultiplier M B u):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] fun x=>g x*u x :=
  (disk_bounded_multiplier_memLp M B u).coeFn_toLp

theorem disk_bounded_multiplier_inner_integral {g : ℝ×ℝ→ℝ} {C : ℝ}
    (M : Measurable g) (B : ∀ᵐx ∂diskMeasure,‖g x‖≤C) (u v : DiskGradientL2):
    inner ℝ (diskBoundedMultiplier M B u) v=∫x,g x*u x*v x ∂diskMeasure := by
  let U:=diskBoundedMultiplier M B u
  have R:=actual_L2_inner_real (Lp.memLp U) (Lp.memLp v)
  rw [Lp.toLp_coeFn,Lp.toLp_coeFn] at R
  rw [R]
  apply integral_congr_ae
  filter_upwards [disk_bounded_multiplier_repr M B u] with x X
  change U x=g x*u x at X
  rw [X]

theorem disk_bounded_multiplier_inner_integrable {g : ℝ×ℝ→ℝ} {C : ℝ}
    (M : Measurable g) (B : ∀ᵐx ∂diskMeasure,‖g x‖≤C) (u v : DiskGradientL2):
    Integrable (fun x=>g x*u x*v x) diskMeasure := by
  apply ((Lp.memLp (diskBoundedMultiplier M B u)).integrable_mul (Lp.memLp v)).congr
  filter_upwards [disk_bounded_multiplier_repr M B u] with x X
  change (diskBoundedMultiplier M B u) x*v x=g x*u x*v x
  rw [X]

#print axioms disk_bounded_multiplier_inner_integral
end AdS4CFT3.DiskQES.Covariant
