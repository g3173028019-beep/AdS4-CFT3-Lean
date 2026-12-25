import AdS4CFT3.DiskQESAngularWeakAreaFenchelDual

/-!
# Strong midpoint convexity of the true square-root dual cost
Unlike the primal exact area, the dual density is
uniformly strongly convex on its closed saturation
disk. The actual midpoint gap is at least one eighth
the squared Euclidean current difference. This follows
from the complementary square-root identity and the
fact that both dual roots are at most one. It is an
exact finite-spin current estimate valid even at
saturated boundary values and is suited to existence/
uniqueness of a minimizing measured dual field.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_dual_current_midpoint_saturation {t j k p q : ℝ}
    (J : t^2*(j^2+k^2)≤1) (P : t^2*(p^2+q^2)≤1):
    t^2*(((j+p)/2)^2+((k+q)/2)^2)≤1 := by
  nlinarith only [J,P,mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg (j-p)) (sq_nonneg (k-q)))]

theorem actual_area_dual_midpoint_strong_convexity {t j k p q : ℝ} (T : 0<t)
    (J : t^2*(j^2+k^2)≤1) (P : t^2*(p^2+q^2)≤1):
    exactAreaDualDensity t ((j+p)/2) ((k+q)/2)+((j-p)^2+(k-q)^2)/8≤
      (exactAreaDualDensity t j k+exactAreaDualDensity t p q)/2 := by
  let A:=sqrt (1-t^2*(j^2+k^2))
  let B:=sqrt (1-t^2*(p^2+q^2))
  let C:=sqrt (1-t^2*(((j+p)/2)^2+((k+q)/2)^2))
  let D:=(A+B)/2
  have A0:0≤A:=sqrt_nonneg _
  have B0:0≤B:=sqrt_nonneg _
  have C0:0≤C:=sqrt_nonneg _
  have D0:0≤D:=by unfold D;positivity
  have A2:A^2=1-t^2*(j^2+k^2):=sq_sqrt (sub_nonneg.mpr J)
  have B2:B^2=1-t^2*(p^2+q^2):=sq_sqrt (sub_nonneg.mpr P)
  have C2:C^2=1-t^2*(((j+p)/2)^2+((k+q)/2)^2):=
    sq_sqrt (sub_nonneg.mpr (actual_dual_current_midpoint_saturation J P))
  have A1:A≤1:=by
    apply (sq_le_sq₀ A0 zero_le_one).mp
    nlinarith only [A2,mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg j) (sq_nonneg k))]
  have B1:B≤1:=by
    apply (sq_le_sq₀ B0 zero_le_one).mp
    nlinarith only [B2,mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg p) (sq_nonneg q))]
  have C1:C≤1:=by
    apply (sq_le_sq₀ C0 zero_le_one).mp
    nlinarith only [C2,mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg ((j+p)/2)) (sq_nonneg ((k+q)/2)))]
  have D1:D≤1:=by unfold D;linarith only [A1,B1]
  have G:C^2-D^2≥t^2*((j-p)^2+(k-q)^2)/4:=by
    unfold D
    nlinarith only [A2,B2,C2,sq_nonneg (A-B)]
  have L:D≤C:=by
    apply (sq_le_sq₀ D0 C0).mp
    have N:0≤t^2*((j-p)^2+(k-q)^2)/4:=by positivity
    linarith only [G,N]
  have F:t^2*((j-p)^2+(k-q)^2)/4≤2*(C-D):=by
    have N:=mul_nonneg (sub_nonneg.mpr L) (show 0≤2-(C+D) by linarith only [C1,D1])
    nlinarith only [G,N]
  unfold exactAreaDualDensity
  change (1-C)/t^2+((j-p)^2+(k-q)^2)/8≤((1-A)/t^2+(1-B)/t^2)/2
  apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos T))
  field_simp [T.ne']
  unfold D at F
  nlinarith only [F]

#print axioms actual_area_dual_midpoint_strong_convexity
end AdS4CFT3.DiskQES.Angular
