import AdS4CFT3.DiskQESAngularWeakAreaCapacityRecession

/-!
# Exact pointwise Legendre dual of the physical square-root area density
In the Jacobi-weighted derivative frame, the dual
current (j,k) has saturation disk t²(j²+k²)≤1.
The exact area density a_t(r,a)=(sqrt(1+t²(r²+a²))−1)/t²
has dual cost b_t(j,k)=(1−sqrt(1−t²(j²+k²)))/t².
The Fenchel inequality follows from the physical
three-component Cauchy identity; strict subcritical
current allows its exact inverse height-gradient
and attains equality. No assumed polynomial
approximation or unphysical unrestricted dual flux.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def exactAreaPrimalDensity (t r a : ℝ):ℝ:=(sqrt (1+t^2*(r^2+a^2))-1)/t^2

def exactAreaDualDensity (t j k : ℝ):ℝ:=(1-sqrt (1-t^2*(j^2+k^2)))/t^2

theorem actual_area_fenchel_inequality {t j k : ℝ} (T : 0<t)
    (J : t^2*(j^2+k^2)≤1) (r a : ℝ):
    j*r+k*a≤exactAreaPrimalDensity t r a+exactAreaDualDensity t j k := by
  let A:=sqrt (1+t^2*(r^2+a^2))
  let B:=sqrt (1-t^2*(j^2+k^2))
  have A0:0≤A:=sqrt_nonneg _
  have A2:A^2=1+t^2*(r^2+a^2):=sq_sqrt (by positivity)
  have B2:B^2=1-t^2*(j^2+k^2):=sq_sqrt (sub_nonneg.mpr J)
  have E:(B+t^2*(r*j+a*k))^2≤A^2:=by
    have C:(B+t^2*(r*j+a*k))^2+(t*r*B-t*j)^2+
      (t*a*B-t*k)^2+(t^2*(r*k-a*j))^2=
      (1+t^2*(r^2+a^2))*(B^2+t^2*(j^2+k^2)):=by ring
    rw [B2,show 1-t^2*(j^2+k^2)+t^2*(j^2+k^2)=1 by ring,mul_one,←A2] at C
    nlinarith only [C,sq_nonneg (t*r*B-t*j),sq_nonneg (t*a*B-t*k),sq_nonneg (t^2*(r*k-a*j))]
  have F:B+t^2*(r*j+a*k)≤A:=(le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) A0).mp (by rwa [sq_abs]))
  unfold exactAreaPrimalDensity exactAreaDualDensity
  change j*r+k*a≤(A-1)/t^2+(1-B)/t^2
  rw [←add_div]
  apply (le_div_iff₀ (sq_pos_of_pos T)).mpr
  nlinarith only [F]

theorem actual_area_fenchel_dual_nonneg {t j k : ℝ} (T : 0<t) (J : t^2*(j^2+k^2)≤1):
    0≤exactAreaDualDensity t j k := by
  have B:sqrt (1-t^2*(j^2+k^2))≤1:=by
    calc
      _≤sqrt 1:=sqrt_le_sqrt (sub_le_self _ (show 0≤t^2*(j^2+k^2) by positivity))
      _=1:=sqrt_one
  exact div_nonneg (sub_nonneg.mpr B) (sq_nonneg _)

theorem actual_area_fenchel_dual_bound {t j k : ℝ} (T : 0<t) (J : t^2*(j^2+k^2)≤1):
    exactAreaDualDensity t j k≤j^2+k^2 := by
  let B:=sqrt (1-t^2*(j^2+k^2))
  have B0:0≤B:=sqrt_nonneg _
  have B2:B^2=1-t^2*(j^2+k^2):=sq_sqrt (sub_nonneg.mpr J)
  have E:exactAreaDualDensity t j k=(j^2+k^2)/(1+B):=by
    unfold exactAreaDualDensity
    change (1-B)/t^2=_
    field_simp [T.ne',(show 0<1+B by positivity).ne']
    nlinarith only [B2]
  rw [E]
  exact div_le_self (by positivity) (by linarith only [B0])

theorem actual_area_fenchel_inverse_equality {t j k : ℝ} (T : 0<t)
    (J : t^2*(j^2+k^2)<1):
    let B:=sqrt (1-t^2*(j^2+k^2))
    let r:=j/B
    let a:=k/B
    j*r+k*a=exactAreaPrimalDensity t r a+exactAreaDualDensity t j k := by
  dsimp only
  let B:=sqrt (1-t^2*(j^2+k^2))
  have B0:0<B:=sqrt_pos.mpr (sub_pos.mpr J)
  have B2:B^2=1-t^2*(j^2+k^2):=sq_sqrt (sub_pos.mpr J).le
  have R:1+t^2*((j/B)^2+(k/B)^2)=B⁻¹^2:=by
    field_simp [B0.ne']
    nlinarith only [B2]
  unfold exactAreaPrimalDensity exactAreaDualDensity
  change j*(j/B)+k*(k/B)=(sqrt (1+t^2*((j/B)^2+(k/B)^2))-1)/t^2+(1-B)/t^2
  rw [R,sqrt_sq (inv_nonneg.mpr B0.le)]
  field_simp [T.ne',B0.ne']
  nlinarith only [B2]

#print axioms actual_area_fenchel_inequality
#print axioms actual_area_fenchel_inverse_equality
end AdS4CFT3.DiskQES.Angular
