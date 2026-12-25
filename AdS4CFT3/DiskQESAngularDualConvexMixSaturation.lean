import AdS4CFT3.DiskQESAngularPrimalEnergyBoundAttainment

/-!
# Exact physical dual convex mixing and strict gain at saturation
For currents j,k in the true closed saturation disk,
their real convex blend remains admissible. The
complementary gap dominates the convex blend of
individual gaps, and the square-root is above the
blend of individual roots. At a saturated j and
uniformly subcritical k of gap δ>0, a small blend
s≤δ/4 gains at least sqrt(sδ)/2 in dual cost relative
to its convex average (physical t≤1). This exact
square-root boundary behavior is the key to ruling
out positive-measure saturation of an optimal current
when a strict feasible comparison exists.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_area_dual_convex_mix_gap {t j k p q s : ℝ} (S0 : 0≤s) (S1 : s≤1)
    (J : t^2*(j^2+k^2)≤1) (K : t^2*(p^2+q^2)≤1):
    let r:=(1-s)*j+s*p
    let a:=(1-s)*k+s*q
    (1-s)*(1-t^2*(j^2+k^2))+s*(1-t^2*(p^2+q^2))≤1-t^2*(r^2+a^2) ∧
    t^2*(r^2+a^2)≤1 := by
  dsimp only
  have N:0≤s*(1-s)*t^2*((j-p)^2+(k-q)^2):=by positivity
  have A:0≤(1-s)*(1-t^2*(j^2+k^2))+s*(1-t^2*(p^2+q^2)):=
    add_nonneg (mul_nonneg (sub_nonneg.mpr S1) (sub_nonneg.mpr J)) (mul_nonneg S0 (sub_nonneg.mpr K))
  constructor <;> nlinarith only [N,A]

theorem actual_area_dual_convex_mix_root {t j k p q s : ℝ} (S0 : 0≤s) (S1 : s≤1)
    (J : t^2*(j^2+k^2)≤1) (K : t^2*(p^2+q^2)≤1):
    (1-s)*sqrt (1-t^2*(j^2+k^2))+s*sqrt (1-t^2*(p^2+q^2))≤
      sqrt (1-t^2*(((1-s)*j+s*p)^2+((1-s)*k+s*q)^2)) := by
  let A:=sqrt (1-t^2*(j^2+k^2))
  let B:=sqrt (1-t^2*(p^2+q^2))
  let C:=sqrt (1-t^2*(((1-s)*j+s*p)^2+((1-s)*k+s*q)^2))
  have L:=actual_area_dual_convex_mix_gap S0 S1 J K
  have A2:A^2=1-t^2*(j^2+k^2):=sq_sqrt (sub_nonneg.mpr J)
  have B2:B^2=1-t^2*(p^2+q^2):=sq_sqrt (sub_nonneg.mpr K)
  have C2:C^2=1-t^2*(((1-s)*j+s*p)^2+((1-s)*k+s*q)^2):=
    sq_sqrt (sub_nonneg.mpr L.2)
  have E:0≤s*(1-s)*(A-B)^2:=by positivity
  have Z:(1-s)*A^2+s*B^2≤C^2:=by
    rw [A2,B2,C2]
    exact L.1
  have C0:0≤C:=sqrt_nonneg _
  change (1-s)*A+s*B≤C
  apply (sq_le_sq₀ (by positivity) C0).mp
  nlinarith only [Z,E]

theorem actual_area_dual_convex_mix_density {t j k p q s : ℝ} (T : 0<t) (S0 : 0≤s) (S1 : s≤1)
    (J : t^2*(j^2+k^2)≤1) (K : t^2*(p^2+q^2)≤1):
    exactAreaDualDensity t ((1-s)*j+s*p) ((1-s)*k+s*q)≤
      (1-s)*exactAreaDualDensity t j k+s*exactAreaDualDensity t p q := by
  have A:=actual_area_dual_convex_mix_root S0 S1 J K
  unfold exactAreaDualDensity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos T)
  field_simp [T.ne']
  nlinarith only [A]

theorem actual_area_dual_saturation_strict_gain {t j k p q s δ : ℝ}
    (T : 0<t) (T1 : t≤1) (D : 0<δ) (S : 0<s) (S1 : s≤1) (S2 : s≤δ/4)
    (J : t^2*(j^2+k^2)=1) (K : δ≤1-t^2*(p^2+q^2)):
    exactAreaDualDensity t ((1-s)*j+s*p) ((1-s)*k+s*q)+sqrt (s*δ)/2≤
      (1-s)*exactAreaDualDensity t j k+s*exactAreaDualDensity t p q := by
  have K0:t^2*(p^2+q^2)≤1:=by linarith only [K,D]
  have L:=actual_area_dual_convex_mix_gap S.le S1 J.le K0
  have R:s*δ≤1-t^2*(((1-s)*j+s*p)^2+((1-s)*k+s*q)^2):=by
    have L0:(1-s)*(1-t^2*(j^2+k^2))+s*(1-t^2*(p^2+q^2))≤1-t^2*(((1-s)*j+s*p)^2+((1-s)*k+s*q)^2):=L.1
    rw [J,sub_self,mul_zero,zero_add] at L0
    exact (mul_le_mul_of_nonneg_left K S.le).trans L0
  have U:=sqrt_le_sqrt R
  have A:sqrt (1-t^2*(p^2+q^2))≤1:=by
    calc
      _≤sqrt 1:=sqrt_le_sqrt (sub_le_self _ (by positivity : 0≤t^2*(p^2+q^2)))
      _=1:=sqrt_one
  have B:s≤sqrt (s*δ)/2:=by
    apply (sq_le_sq₀ S.le (by positivity)).mp
    rw [div_pow,sq_sqrt (mul_nonneg S.le D.le)]
    nlinarith only [mul_le_mul_of_nonneg_left S2 S.le]
  have C:t^2≤1:=by nlinarith only [mul_nonneg T.le (sub_nonneg.mpr T1)]
  have Y:t^2*(sqrt (s*δ)/2)≤sqrt (s*δ)/2:=by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right C (show 0≤sqrt (s*δ)/2 by positivity))
  unfold exactAreaDualDensity
  rw [J,sub_self,sqrt_zero,sub_zero]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos T)
  field_simp [T.ne']
  nlinarith only [U,A,B,Y,mul_le_mul_of_nonneg_left A S.le]

#print axioms actual_area_dual_convex_mix_density
#print axioms actual_area_dual_saturation_strict_gain
end AdS4CFT3.DiskQES.Angular
