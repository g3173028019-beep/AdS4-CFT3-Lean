import AdS4CFT3.DiskQESAngularAffineQESFenchelDualCertificate

/-!
# Genuine inverse gradient of a uniformly subcritical weak dual field
A supplied actual L² physical current with uniform
positive gap δ(t,φ)=1−t²|j|² admits an inverse weighted
gradient j/sqrt δ in actual L². Its complementary
physical area root equals 1/sqrt δ on the measured
disk. The exact normalized nonlinear area map therefore
returns the original dual current. This is an actual
complete weak current-to-gradient inversion, distinct
from assuming that the inverse belongs to the physical
gradient closure (a compatibility requirement).
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualWeakDualGap (j : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  1-x.1^2*((j 0 x)^2+(j 1 x)^2)

theorem actual_weak_dual_gap_measurable (j : DiskEnergyHilbert):
    AEMeasurable (actualWeakDualGap j) diskMeasure := by
  have R:AEMeasurable (fun x=>j 0 x) diskMeasure:=(Lp.memLp (j 0)).aestronglyMeasurable.aemeasurable
  have A:AEMeasurable (fun x=>j 1 x) diskMeasure:=(Lp.memLp (j 1)).aestronglyMeasurable.aemeasurable
  exact aemeasurable_const.sub ((measurable_fst.aemeasurable.pow_const (2:ℕ)).mul
    ((R.pow_const (2:ℕ)).add (A.pow_const (2:ℕ))))

theorem actual_weak_dual_inverse_memLp (j : DiskEnergyHilbert) {δ : ℝ} (D : 0<δ)
    (J : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x) (i : Fin 2):
    MemLp (fun x=>j i x/sqrt (actualWeakDualGap j x)) 2 diskMeasure := by
  have A:(MemLp (fun x=> (sqrt δ)⁻¹*‖j i x‖) 2 diskMeasure):=((Lp.memLp (j i)).norm).const_mul _
  apply A.mono' (((Lp.memLp (j i)).aestronglyMeasurable.aemeasurable.div
    (continuous_sqrt.measurable.comp_aemeasurable (actual_weak_dual_gap_measurable j))).aestronglyMeasurable)
  filter_upwards [J] with x X
  have G:0<sqrt (actualWeakDualGap j x):=sqrt_pos.mpr (D.trans_le X)
  have B:0<sqrt δ:=sqrt_pos.mpr D
  change ‖j i x/sqrt (actualWeakDualGap j x)‖≤(sqrt δ)⁻¹*‖j i x‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos G,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (abs_nonneg _) B (sqrt_le_sqrt X)

def actualWeakDualInverseGradient (j : DiskEnergyHilbert) {δ : ℝ} (D : 0<δ)
    (J : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x):DiskEnergyHilbert:=
  WithLp.toLp 2 ![(actual_weak_dual_inverse_memLp j D J 0).toLp _,
    (actual_weak_dual_inverse_memLp j D J 1).toLp _]

theorem actual_weak_dual_inverse_representatives (j : DiskEnergyHilbert) {δ : ℝ} (D : 0<δ)
    (J : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x):
    ((actualWeakDualInverseGradient j D J) 0:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>j 0 x/sqrt (actualWeakDualGap j x)) ∧
    ((actualWeakDualInverseGradient j D J) 1:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>j 1 x/sqrt (actualWeakDualGap j x)):=
  ⟨(actual_weak_dual_inverse_memLp j D J 0).coeFn_toLp,(actual_weak_dual_inverse_memLp j D J 1).coeFn_toLp⟩

theorem actual_weak_dual_inverse_normalization {t r a : ℝ} (J : 0<1-t^2*(r^2+a^2)):
    let z:=sqrt (1-t^2*(r^2+a^2))
    let R:=r/z
    let A:=a/z
    R/sqrt (1+t^2*(R^2+A^2))=r ∧ A/sqrt (1+t^2*(R^2+A^2))=a := by
  dsimp only
  let z:=sqrt (1-t^2*(r^2+a^2))
  have Z:0<z:=sqrt_pos.mpr J
  have E:z^2=1-t^2*(r^2+a^2):=sq_sqrt J.le
  have F:1+t^2*((r/z)^2+(a/z)^2)=z⁻¹^2:=by
    field_simp [Z.ne']
    nlinarith only [E]
  change (r/z)/sqrt (1+t^2*((r/z)^2+(a/z)^2))=r ∧
    (a/z)/sqrt (1+t^2*((r/z)^2+(a/z)^2))=a
  rw [F,sqrt_sq (inv_nonneg.mpr Z.le)]
  constructor <;>field_simp [Z.ne']

theorem actual_weak_dual_inverse_gradient_normalizes (j : DiskEnergyHilbert) {δ : ℝ} (D : 0<δ)
    (J : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x):
    exactWeakAreaForceVector (actualWeakDualInverseGradient j D J)=j := by
  let u:=actualWeakDualInverseGradient j D J
  obtain ⟨R,T⟩:=actual_weak_dual_inverse_representatives j D J
  obtain ⟨A,B⟩:=actual_weak_area_force_vector_representatives u
  apply PiLp.ext
  intro i
  fin_cases i
  · apply Lp.ext
    filter_upwards [R,T,A,J] with x X Y U V
    change ((exactWeakAreaForceVector u) 0) x=j 0 x
    rw [U]
    change u 0 x/sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))=j 0 x
    rw [X,Y]
    exact (actual_weak_dual_inverse_normalization (D.trans_le V)).1
  · apply Lp.ext
    filter_upwards [R,T,B,J] with x X Y U V
    change ((exactWeakAreaForceVector u) 1) x=j 1 x
    rw [U]
    change u 1 x/sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))=j 1 x
    rw [X,Y]
    exact (actual_weak_dual_inverse_normalization (D.trans_le V)).2

#print axioms actual_weak_dual_inverse_gradient_normalizes
end AdS4CFT3.DiskQES.Angular
