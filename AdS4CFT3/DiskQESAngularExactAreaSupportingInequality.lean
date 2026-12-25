import AdS4CFT3.DiskQESAngularExactWeakAreaStrictMonotonicity

/-!
# Exact physical nonlinear area supporting inequality
At positive physical depth the rationalized square-root
area density is convex in the two genuine weighted
gradient components. The exact force at the base graph
supports the density globally, by a direct three-vector
Cauchy inequality with first component one. Integration
over the actual physical measure gives the global
supporting inequality on the entire complete weak
gradient space, without a perturbative graph premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem physical_pair_area_supporting {t : ℝ} (T : 0<t) (r a s b : ℝ):
    (r*(s-r)+a*(b-a))/physicalPairAreaRoot t r a≤
      damped 1 t ((s^2+b^2)/2)-damped 1 t ((r^2+a^2)/2) := by
  let A:=physicalPairAreaRoot t r a
  let B:=physicalPairAreaRoot t s b
  let p:=r^2+a^2
  let q:=s^2+b^2
  let c:=r*s+a*b
  have A0:0<A:=physical_pair_area_root_pos t r a
  have B0:0<B:=physical_pair_area_root_pos t s b
  have P:0≤p:=by unfold p;positivity
  have Q:0≤q:=by unfold q;positivity
  have A2:A^2=1+t^2*p:=sq_sqrt (by positivity)
  have B2:B^2=1+t^2*q:=sq_sqrt (by positivity)
  have C:c^2≤p*q:=by unfold c p q;nlinarith only [sq_nonneg (r*b-a*s)]
  have D:0≤p+q-2*c:=by unfold p q c;nlinarith only [sq_nonneg (r-s),sq_nonneg (a-b)]
  have K:(1+t^2*c)^2≤(A*B)^2:=by
    rw [mul_pow,A2,B2]
    have E:=mul_le_mul_of_nonneg_left C (sq_nonneg (t^2))
    have Z:=mul_nonneg (sq_nonneg t) D
    nlinarith only [E,Z]
  have L:1+t^2*c≤A*B:=(le_abs_self _).trans
    ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg A0.le B0.le)).mp (by rwa [sq_abs]))
  rw [physical_damped_one_rationalized T (by positivity : 0≤(s^2+b^2)/2),
      physical_damped_one_rationalized T (by positivity : 0≤(r^2+a^2)/2)]
  rw [show sqrt (1+2*t^2*((s^2+b^2)/2))=B by unfold B physicalPairAreaRoot;congr 1;ring,
    show sqrt (1+2*t^2*((r^2+a^2)/2))=A by unfold A physicalPairAreaRoot;congr 1;ring]
  change (r*(s-r)+a*(b-a))/A≤(B-1)/t^2-(A-1)/t^2
  apply le_of_mul_le_mul_left _ (mul_pos A0 (sq_pos_of_pos T))
  have H:A*t^2*((r*(s-r)+a*(b-a))/A)=t^2*(c-p):=by
    unfold c p
    field_simp [A0.ne'] <;>ring
  have Z:A*t^2*((B-1)/t^2-(A-1)/t^2)=A*B-A^2:=by
    field_simp [T.ne'] <;>ring
  rw [H,Z]
  nlinarith only [A2,L]

theorem actual_weak_area_supporting_inequality (u v : DiskEnergyHilbert):
    actualWeakAreaDirectionalVariation u (v-u)≤weakPhysicalAreaDefect v-weakPhysicalAreaDefect u := by
  unfold actualWeakAreaDirectionalVariation weakPhysicalAreaDefect
  rw [←integral_sub (weak_physical_area_integrable v) (weak_physical_area_integrable u)]
  apply integral_mono_ae (exact_weak_area_directional_density_integrable u (v-u))
    ((weak_physical_area_integrable v).sub (weak_physical_area_integrable u))
  filter_upwards [Lp.coeFn_sub (v 0) (u 0),Lp.coeFn_sub (v 1) (u 1),ae_actual_depth] with x R A X
  unfold actualWeakAreaDirectionalDensity actualAreaLineForce weakPhysicalAreaDensity weakJacobiDensity
  simp only [zero_mul,add_zero,Pi.sub_apply]
  change (u 0 x*((v 0-u 0:DiskGradientL2) x)+u 1 x*((v 1-u 1:DiskGradientL2) x))/
    sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))≤_
  rw [R,A,Pi.sub_apply,Pi.sub_apply]
  exact physical_pair_area_supporting X.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x)

#print axioms actual_weak_area_supporting_inequality
end AdS4CFT3.DiskQES.Angular
