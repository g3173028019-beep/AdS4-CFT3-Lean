import AdS4CFT3.DiskQESCovariantModularFiniteBregman

/-!
# Actual finite arbitrary-angle modular response and stress-controlled convexity

Integrate the exact moving-ray remainder over the full angular
circle. For arbitrary continuous nonuniform positive cuts, the
finite affine-subtracted modular charge is precisely the integral of
the local interval stress weighting; no differentiability of the cut
in angle is required. Nonnegative ray stress implies finite convexity
in inverse radius, with strictness when a cut changes in a positive
stress region.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeModular

def shapeRemainder (T : ℝ×ℝ→ℝ) (b c : ℝ→ℝ) :=
  ∫φ in -π..π,rayRemainder (fun r=>T (φ,r)) (b φ) (c φ)

theorem angular_force_cont {T : ℝ×ℝ→ℝ} (C : Continuous T) {b v : ℝ→ℝ}
    (B : Continuous b) (V : Continuous v) (P : ∀φ,0<b φ) :
    Continuous (fun φ=>rayForce (fun r=>T (φ,r)) (b φ)*v φ) := by
  have H : Continuous (fun φ=>rayMoment T 3 (φ,(b φ)⁻¹)):=
    (rayMoment_cont C 3).comp (continuous_id.prodMk (B.inv₀ (fun φ=>(P φ).ne')))
  exact (H.const_mul (-2*π)).mul V

theorem remainder_cont {T : ℝ×ℝ→ℝ} (C : Continuous T) {b c : ℝ→ℝ}
    (B : Continuous b) (D : Continuous c) (P : ∀φ,0<b φ) (Q : ∀φ,0<c φ) :
    Continuous (fun φ=>rayRemainder (fun r=>T (φ,r)) (b φ) (c φ)) := by
  have E (φ : ℝ) : rayRemainder (fun r=>T (φ,r)) (b φ) (c φ)=
      sector T c φ-sector T b φ-(rayForce (fun r=>T (φ,r)) (b φ)*(c φ-b φ)) := by
    have Cφ : Continuous (fun r:ℝ=>T (φ,r)):=C.comp (continuous_const.prodMk continuous_id)
    rw [←exact_ray_remainder Cφ (b φ) (c φ)]
    unfold sector; ring
  simp_rw [E]
  exact ((sector_cont C D Q).sub (sector_cont C B P)).sub (angular_force_cont C B (D.sub B) P)

theorem actual_finite_shape_remainder {T : ℝ×ℝ→ℝ} (C : Continuous T) {b c : ℝ→ℝ}
    (B : Continuous b) (D : Continuous c) (P : ∀φ,0<b φ) (Q : ∀φ,0<c φ) :
    charge T c-charge T b-shapeForce T b (fun φ=>c φ-b φ)=shapeRemainder T b c := by
  have I := (sector_cont C D Q).intervalIntegrable (μ:=volume) (-π) π
  have J := (sector_cont C B P).intervalIntegrable (μ:=volume) (-π) π
  have K : IntervalIntegrable (fun φ=>rayForce (fun r=>T (φ,r)) (b φ)*(c φ-b φ)) volume (-π) π := (angular_force_cont C B (D.sub B) P).intervalIntegrable _ _
  unfold charge shapeForce shapeRemainder
  change (∫φ in -π..π,sector T c φ)-(∫φ in -π..π,sector T b φ)-
    (∫φ in -π..π,rayForce (fun r=>T (φ,r)) (b φ)*(c φ-b φ))=_
  rw [←intervalIntegral.integral_sub I J,←intervalIntegral.integral_sub (I.sub J) K]
  apply intervalIntegral.integral_congr
  intro φ _
  change sector T c φ-sector T b φ-rayForce (fun r=>T (φ,r)) (b φ)*(c φ-b φ)=_
  unfold sector
  have Cφ : Continuous (fun r:ℝ=>T (φ,r)):=C.comp (continuous_const.prodMk continuous_id)
  rw [mul_comm (rayForce _ _),exact_ray_remainder Cφ]

theorem actual_finite_support {T : ℝ×ℝ→ℝ} (C : Continuous T) {b c : ℝ→ℝ}
    (B : Continuous b) (D : Continuous c) (P : ∀φ,0<b φ) (Q : ∀φ,0<c φ)
    (H : ∀φ∈angleDomain,∀r∈uIcc (b φ)⁻¹ (c φ)⁻¹,0≤T (φ,r)) :
    charge T b+shapeForce T b (fun φ=>c φ-b φ)≤charge T c := by
  have E:=actual_finite_shape_remainder C B D P Q
  have F : 0≤shapeRemainder T b c := by
    unfold shapeRemainder
    apply intervalIntegral.integral_nonneg angle_order
    intro φ Z; exact ray_remainder_nonneg (P φ) (Q φ) (H φ Z)
  linarith only [E,F]

theorem actual_finite_support_strict {T : ℝ×ℝ→ℝ} (C : Continuous T) {b c : ℝ→ℝ}
    (B : Continuous b) (D : Continuous c) (P : ∀φ,0<b φ) (Q : ∀φ,0<c φ)
    (H : ∀φ∈angleDomain,∀r∈uIcc (b φ)⁻¹ (c φ)⁻¹,0≤T (φ,r))
    (N : ∃φ∈angleDomain,b φ≠c φ ∧ ∀r∈uIoo (b φ)⁻¹ (c φ)⁻¹,0<T (φ,r)) :
    charge T b+shapeForce T b (fun φ=>c φ-b φ)<charge T c := by
  obtain ⟨φ,F,U,V⟩:=N
  have E:=actual_finite_shape_remainder C B D P Q
  have J : 0<shapeRemainder T b c := by
    unfold shapeRemainder
    have CF:=remainder_cont C B D P Q
    have A:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f:=fun _=>0) (g:=fun φ=>rayRemainder (fun r=>T (φ,r)) (b φ) (c φ))
      (a:= -π) (b:=π) (by linarith only [pi_pos]) continuousOn_const CF.continuousOn
      (fun x X=>ray_remainder_nonneg (P x) (Q x) (H x (Ioc_subset_Icc_self X)))
      ⟨φ,F,ray_remainder_strict (C.comp (continuous_const.prodMk continuous_id)) (P φ) (Q φ) (by exact U) V⟩
    simpa using A
  linarith only [E,J]

theorem ray_modular_convex {T : ℝ→ℝ} (C : Continuous T) {b c s : ℝ}
    (B : 0<b) (D : 0<c) (S : s∈Icc (0:ℝ) 1)
    (H : ∀r>0,0≤T r) :
    rayCharge T ((1-s)*b+s*c)≤(1-s)*rayCharge T b+s*rayCharge T c := by
  let v:=(1-s)*b+s*c
  have V : 0<v := by
    rcases S.1.lt_or_eq with P|P
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr S.2) B.le) (mul_pos P D)
    · have Q : s=0:=P.symm
      unfold v; rw [Q]; simpa using B
  have HP (r : ℝ) (R : r∈uIcc v⁻¹ b⁻¹) : 0≤T r := by
    apply H; exact (lt_min (inv_pos.mpr V) (inv_pos.mpr B)).trans_le R.1
  have HQ (r : ℝ) (R : r∈uIcc v⁻¹ c⁻¹) : 0≤T r := by
    apply H; exact (lt_min (inv_pos.mpr V) (inv_pos.mpr D)).trans_le R.1
  have F:=exact_ray_remainder C v b
  have G:=exact_ray_remainder C v c
  have A:=ray_remainder_nonneg V B HP
  have A1:=ray_remainder_nonneg V D HQ
  have I:=mul_nonneg (sub_nonneg.mpr S.2) A
  have J:=mul_nonneg S.1 A1
  unfold v at F G I J
  rw [←F] at I; rw [←G] at J
  nlinarith only [I,J]

theorem angular_modular_convex {T : ℝ×ℝ→ℝ} (C : Continuous T) {b c : ℝ→ℝ}
    (B : Continuous b) (D : Continuous c) (P : ∀φ,0<b φ) (Q : ∀φ,0<c φ)
    {s : ℝ} (S : s∈Icc (0:ℝ) 1) (H : ∀φ r,0<r→0≤T (φ,r)) :
    charge T (fun φ=>(1-s)*b φ+s*c φ)≤(1-s)*charge T b+s*charge T c := by
  have V : ∀φ,0<(1-s)*b φ+s*c φ := by
    intro φ; rcases S.1.lt_or_eq with E|E
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr S.2) (P φ).le) (mul_pos E (Q φ))
    · rw [←E]; simpa using P φ
  have CV : Continuous (fun φ=>(1-s)*b φ+s*c φ):=(B.const_mul _).add (D.const_mul _)
  have I:=(sector_cont C CV V).intervalIntegrable (μ:=volume) (-π) π
  have J:=(sector_cont C B P).intervalIntegrable (μ:=volume) (-π) π
  have K:=(sector_cont C D Q).intervalIntegrable (μ:=volume) (-π) π
  change (∫φ in -π..π,sector T (fun φ=>(1-s)*b φ+s*c φ) φ)≤(1-s)*(∫φ in -π..π,sector T b φ)+s*(∫φ in -π..π,sector T c φ)
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (J.const_mul _) (K.const_mul _)]
  exact intervalIntegral.integral_mono_on angle_order I ((J.const_mul _).add (K.const_mul _))
    (fun φ _=>ray_modular_convex (C.comp (continuous_const.prodMk continuous_id)) (P φ) (Q φ) S (H φ))

#print axioms actual_finite_support_strict
#print axioms angular_modular_convex
end AdS4CFT3.DiskQES.ConeModular
