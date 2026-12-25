import AdS4CFT3.DiskQESAngularExactAreaSupportingInequality
import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity

/-!
# Exact square-root area strong support between finite scaled-slope gradients
The global exact area is strictly convex but not
quadratically coercive. Between two actual gradient
vectors obeying t²|u|²≤1 and t²|v|²≤1, the true area
supporting deficit is at least ‖v−u‖²/6. This follows
directly from the same three-component Cauchy identity
as the global support inequality, with a finite denominator
bound. It supplies strong physical energy convergence
for families of Galerkin stationary solutions having a
uniform actual finite-slope bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem physical_pair_area_local_strong_support {t : ℝ} (T : 0<t) (r a s b : ℝ)
    (U : t^2*(r^2+a^2)≤1) (V : t^2*(s^2+b^2)≤1):
    (r*(s-r)+a*(b-a))/physicalPairAreaRoot t r a+((s-r)^2+(b-a)^2)/6≤
      damped 1 t ((s^2+b^2)/2)-damped 1 t ((r^2+a^2)/2) := by
  let A:=physicalPairAreaRoot t r a
  let B:=physicalPairAreaRoot t s b
  let p:=r^2+a^2
  let q:=s^2+b^2
  let c:=r*s+a*b
  let d:=(s-r)^2+(b-a)^2
  have A0:0<A:=physical_pair_area_root_pos t r a
  have B0:0<B:=physical_pair_area_root_pos t s b
  have A2:A^2=1+t^2*p:=sq_sqrt (by positivity)
  have B2:B^2=1+t^2*q:=sq_sqrt (by positivity)
  have C:c^2≤p*q:=by unfold c p q;nlinarith only [sq_nonneg (r*b-a*s)]
  have D:p+q-2*c=d:=by unfold p q c d;ring
  have D0:0≤d:=by unfold d;positivity
  have K:t^2*d≤(A*B)^2-(1+t^2*c)^2:=by
    rw [mul_pow,A2,B2,←D]
    have E:=mul_le_mul_of_nonneg_left C (sq_nonneg (t^2))
    nlinarith only [E]
  have H:(1+t^2*c)^2≤(A*B)^2:=by
    have N:=mul_nonneg (sq_nonneg t) D0
    linarith only [K,N]
  have L:|1+t^2*c|≤A*B:=(sq_le_sq₀ (abs_nonneg _) (mul_nonneg A0.le B0.le)).mp (by rwa [sq_abs])
  have L1:0≤A*B-(1+t^2*c):=sub_nonneg.mpr ((le_abs_self _).trans L)
  have A3:A^2≤2:=by change t^2*p≤1 at U;linarith only [A2,U]
  have B3:B^2≤2:=by change t^2*q≤1 at V;linarith only [B2,V]
  have AB:A*B≤2:=by nlinarith only [A3,B3,sq_nonneg (A-B)]
  have L2:A*B+(1+t^2*c)≤4:=by linarith only [AB,(le_abs_self (1+t^2*c)).trans L]
  have S:t^2*d≤4*(A*B-(1+t^2*c)):=by
    have E:=mul_le_mul_of_nonneg_left L2 L1
    nlinarith only [K,E]
  have A4:A≤3/2:=by
    apply (sq_le_sq₀ A0.le (by norm_num)).mp
    linarith only [A3]
  have S0:A*t^2*d≤6*(A*B-(1+t^2*c)):=by
    have E:=mul_le_mul_of_nonneg_right A4 (mul_nonneg (sq_nonneg t) D0)
    nlinarith only [E,S]
  rw [physical_damped_one_rationalized T (by positivity : 0≤(s^2+b^2)/2),
      physical_damped_one_rationalized T (by positivity : 0≤(r^2+a^2)/2)]
  rw [show sqrt (1+2*t^2*((s^2+b^2)/2))=B by unfold B physicalPairAreaRoot;congr 1;ring,
    show sqrt (1+2*t^2*((r^2+a^2)/2))=A by unfold A physicalPairAreaRoot;congr 1;ring]
  change (r*(s-r)+a*(b-a))/A+d/6≤(B-1)/t^2-(A-1)/t^2
  apply (le_of_mul_le_mul_left _ (mul_pos (by norm_num : 0<(6:ℝ)) (mul_pos A0 (sq_pos_of_pos T))))
  have E:6*(A*t^2)*((r*(s-r)+a*(b-a))/A+d/6)=6*t^2*(c-p)+A*t^2*d:=by
    unfold c p
    field_simp [A0.ne'] <;>ring
  have J:6*(A*t^2)*((B-1)/t^2-(A-1)/t^2)=6*(A*B-A^2):=by
    field_simp [T.ne'] <;>ring
  change 6*(A*t^2)*((r*(s-r)+a*(b-a))/A+d/6)≤6*(A*t^2)*((B-1)/t^2-(A-1)/t^2)
  rw [E,J]
  nlinarith only [S0,A2]

theorem actual_weak_area_local_strong_support (u v : DiskEnergyHilbert)
    (U : ∀ᵐx ∂diskMeasure,x.1^2*((u 0 x)^2+(u 1 x)^2)≤1)
    (V : ∀ᵐx ∂diskMeasure,x.1^2*((v 0 x)^2+(v 1 x)^2)≤1):
    actualWeakAreaDirectionalVariation u (v-u)+‖v-u‖^2/6≤weakPhysicalAreaDefect v-weakPhysicalAreaDefect u := by
  let J:=fun x:ℝ×ℝ=>(((v-u) 0 x)^2+((v-u) 1 x)^2)/6
  have I:Integrable J diskMeasure:=
    ((Lp.memLp ((v-u) 0)).integrable_sq.add (Lp.memLp ((v-u) 1)).integrable_sq).div_const 6
  have E:(∫x,J x ∂diskMeasure)=‖v-u‖^2/6:=by
    unfold J
    rw [integral_div,integral_add (Lp.memLp ((v-u) 0)).integrable_sq (Lp.memLp ((v-u) 1)).integrable_sq,
      ←disk_L2_norm_sq_integral,←disk_L2_norm_sq_integral,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  rw [←E]
  unfold actualWeakAreaDirectionalVariation weakPhysicalAreaDefect
  rw [←integral_add (exact_weak_area_directional_density_integrable u (v-u)) I,
    ←integral_sub (weak_physical_area_integrable v) (weak_physical_area_integrable u)]
  apply integral_mono_ae ((exact_weak_area_directional_density_integrable u (v-u)).add I)
    ((weak_physical_area_integrable v).sub (weak_physical_area_integrable u))
  filter_upwards [Lp.coeFn_sub (v 0) (u 0),Lp.coeFn_sub (v 1) (u 1),ae_actual_depth,U,V] with x R A X U0 V0
  unfold J actualWeakAreaDirectionalDensity actualAreaLineForce weakPhysicalAreaDensity weakJacobiDensity
  simp only [zero_mul,add_zero,Pi.sub_apply]
  change (u 0 x*((v 0-u 0:DiskGradientL2) x)+u 1 x*((v 1-u 1:DiskGradientL2) x))/
    sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))+
    (((v 0-u 0:DiskGradientL2) x)^2+((v 1-u 1:DiskGradientL2) x)^2)/6≤_
  rw [R,A,Pi.sub_apply,Pi.sub_apply]
  exact physical_pair_area_local_strong_support X.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x) U0 V0

#print axioms actual_weak_area_local_strong_support
end AdS4CFT3.DiskQES.Angular
