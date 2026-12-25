import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
/-!
# Exact RN shear source Wronskian near the homogeneous threshold

The positive-root axial master has a genuine zero-frequency,
zero-momentum horizon-unit solution Y₀(u)=u. It is normalizable
at the outer boundary. This is the actual origin of the hot
shear diffusion pole, not a putative Taylor expansion of an
arbitrary response. At general charged positive-root K and
causal s the modified Wronskian with u computes the exact UV
source as three moments of the same horizon-unit incoming field.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro

def ufield (u:ℝ):ℂ:=(u:ℂ)
lemma ufield_deriv (u:ℝ):HasDerivAt ufield 1 u:=Complex.ofRealCLM.hasDerivAt

lemma static_radial_shear_regular (a:ℝ):RegularEF a 0 (c0 a) 0 ufield (fun _=>1):=by
  refine ⟨Complex.continuous_ofReal.continuousOn,continuousOn_const,?_⟩
  intro u U
  refine ⟨0,ufield_deriv u,hasDerivAt_const u 1,?_⟩
  unfold ufield V fp c0
  push_cast
  ring

lemma rootP_zero {a:ℝ} (ha:0≤a):rootP a 0=c0 a:=by
  unfold rootP
  have C:0≤c0 a:=by unfold c0;linarith
  rw [mul_zero,add_zero,Real.sqrt_sq C]
  ring

lemma rootP_cont (a:ℝ):Continuous (rootP a):=by unfold rootP;fun_prop

lemma rootP_displacement_exact {a K:ℝ} (ha:0≤a) (K0:0≤K):
    rootP a K-c0 a=4*a*K/rootP a K:=by
  have P:0<rootP a K:=lt_of_lt_of_le (by unfold c0;linarith) (roots_order ha K0).2.1
  apply (eq_div_iff P.ne').mpr
  have E:rootEq a K (rootP a K):=(roots ha K0).1
  unfold rootEq at E
  nlinarith

lemma actual_hot_shear_static_field {a:ℝ} (ha:0≤a) (hot:a<3):
    EqOn (incomingField (K:=0) (c:=c0 a) ha hot (s:=0) (by simp) 1) ufield (Icc 0 1):=by
  obtain ⟨A,H,_⟩:=incoming_spec (K:=0) (c:=c0 a) ha hot (s:=0) (by simp) 1
  apply horizon_unique ha hot (by simp) A (static_radial_shear_regular a)
  simpa [ufield] using H

def shearDW (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  (f a u:ℂ)*(ufield u*D u-Y u)-2*s*ufield u*Y u

lemma shearDW_deriv {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a K c s Y D)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (shearDW a s Y D)
      (-2*s*Y u+(K:ℂ)*ufield u*Y u-((c-c0 a:ℝ):ℂ)*ufield u^2*Y u) u:=by
  obtain ⟨Z,P,Q,E⟩:=A.equation u U
  apply (((fp_is_deriv a u).ofReal_comp.fun_mul
    (((ufield_deriv u).fun_mul Q).fun_sub P)).fun_sub
      (((ufield_deriv u).const_mul (2*s)).fun_mul P)).congr_deriv
  simp only [ufield,V,fp,c0] at E ⊢
  push_cast at E ⊢
  linear_combination (norm:=ring) (u:ℂ)*E

lemma shearDW_C {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a K c s Y D):
    ContinuousOn (shearDW a s Y D) (Icc 0 1):=by
  have F:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) (Icc 0 1):=
    fun u _=>(fp_is_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
  have X:ContinuousOn ufield (Icc 0 1):=Complex.continuous_ofReal.continuousOn
  exact (F.mul ((X.mul A.slopeC).sub A.fieldC)).sub ((X.const_mul (2*s)).mul A.fieldC)

def shearMoment (n:ℕ) (Y:ℝ→ℂ):ℂ:=∫u in (0:ℝ)..1,ufield u^n*Y u

theorem actual_hot_shear_source_Wronskian {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a K c s Y D) (H:Y 1=1):
    Y 0=2*s*(1-shearMoment 0 Y)+(K:ℂ)*shearMoment 1 Y-
      ((c-c0 a:ℝ):ℂ)*shearMoment 2 Y:=by
  have U:ContinuousOn ufield (Icc 0 1):=Complex.continuous_ofReal.continuousOn
  have C0:ContinuousOn (fun u=> -2*s*Y u) (Icc 0 1):=A.fieldC.const_mul _
  have C1:ContinuousOn (fun u=>(K:ℂ)*ufield u*Y u) (Icc 0 1):=(U.const_mul _).mul A.fieldC
  have C2:ContinuousOn (fun u=>((c-c0 a:ℝ):ℂ)*ufield u^2*Y u) (Icc 0 1):=((U.pow 2).const_mul _).mul A.fieldC
  have CI:IntervalIntegrable (fun u=> -2*s*Y u+(K:ℂ)*ufield u*Y u-((c-c0 a:ℝ):ℂ)*ufield u^2*Y u) volume 0 1:=
    ((C0.add C1).sub C2).intervalIntegrable_of_Icc zero_le_one
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (shearDW_C A)
    (fun u U=>shearDW_deriv A U) CI
  have left:shearDW a s Y D 0= -Y 0:=by simp [shearDW,ufield,f]
  have right:shearDW a s Y D 1= -2*s:=by simp [shearDW,ufield,f,H]
  let P0:=fun u:ℝ=> -2*s*Y u
  let P1:=fun u:ℝ=>(K:ℂ)*ufield u*Y u
  let P2:=fun u:ℝ=>((c-c0 a:ℝ):ℂ)*ufield u^2*Y u
  have I0:IntervalIntegrable P0 volume 0 1:=C0.intervalIntegrable_of_Icc zero_le_one
  have I1:IntervalIntegrable P1 volume 0 1:=C1.intervalIntegrable_of_Icc zero_le_one
  have I2:IntervalIntegrable P2 volume 0 1:=C2.intervalIntegrable_of_Icc zero_le_one
  have E:(∫u in (0:ℝ)..1, P0 u+P1 u-P2 u)=
      (∫u in (0:ℝ)..1,P0 u)+(∫u in (0:ℝ)..1,P1 u)-(∫u in (0:ℝ)..1,P2 u):=by
    calc
      _ = (∫u in (0:ℝ)..1,P0 u+P1 u)-(∫u in (0:ℝ)..1,P2 u):=
        intervalIntegral.integral_sub (I0.add I1) I2
      _ = _:=by rw [intervalIntegral.integral_add I0 I1]
  change (∫u in (0:ℝ)..1,P0 u+P1 u-P2 u)=_ at J
  rw [E,left,right] at J
  change (∫u in (0:ℝ)..1,-2*s*Y u)+(∫u in (0:ℝ)..1,(K:ℂ)*ufield u*Y u)-
    (∫u in (0:ℝ)..1,((c-c0 a:ℝ):ℂ)*ufield u^2*Y u)= -2*s-(-Y 0) at J
  have e0:(∫u in (0:ℝ)..1,-2*s*Y u)= -2*s*shearMoment 0 Y:=by simp [shearMoment,intervalIntegral.integral_const_mul]
  have e1:(∫u in (0:ℝ)..1,(K:ℂ)*ufield u*Y u)=(K:ℂ)*shearMoment 1 Y:=by
    unfold shearMoment
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u U
    ring
  have e2:(∫u in (0:ℝ)..1,((c-c0 a:ℝ):ℂ)*ufield u^2*Y u)=((c-c0 a:ℝ):ℂ)*shearMoment 2 Y:=by
    unfold shearMoment
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u U
    ring
  rw [e0,e1,e2] at J
  linear_combination (norm:=ring) -J

lemma static_shear_moment (n:ℕ):shearMoment n ufield=1/((n:ℂ)+2):=by
  unfold shearMoment
  let P:=fun u:ℝ=>(u:ℂ)^(n+2)/((n:ℂ)+2)
  have D:∀u:ℝ,HasDerivAt P (ufield u^n*ufield u) u:=by
    intro u
    have T:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    apply ((T.fun_pow (n+2)).div_const ((n:ℂ)+2)).congr_deriv
    simp only [Nat.cast_add,Nat.cast_ofNat,ufield]
    have p:(n:ℂ)+2≠0:=by exact_mod_cast (show (n+2:ℕ)≠0 by omega)
    rw [show n+2-1=n+1 by omega,pow_succ]
    field_simp [p]
  have C:Continuous (fun u:ℝ=>ufield u^n*ufield u):=(Complex.continuous_ofReal.pow n).mul Complex.continuous_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>D u) (C.intervalIntegrable _ _)]
  simp [P]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
