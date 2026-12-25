import AdS4CFT3.HydroElectricRNVectorCoupledODE
/-!
# Source-free and horizon-regular isobaric electric profile is unique

Horizon regularity fixes the electric Wronskian even if no derivative at
the horizon is supplied. The other integration constant is removed by the
boundary source. This distinguishes a forced stationary transport solution
from arbitrary additions of the homogeneous electric zero mode.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector

def trialFlux (a:ℝ) (V:ℝ→ℝ) (u:ℝ):=Tensor.black a u*deriv V u

def trialInvariant (a:ℝ) (V:ℝ→ℝ) (u:ℝ):=
  Z a u*trialFlux a V u+k a*(Tensor.black a u*V u)+(1-u)*source a u

structure IsRegular (a:ℝ) (V:ℝ→ℝ):Prop where
  continuous : ContinuousOn V (Icc 0 1)
  exterior : ∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ V u
  flux_regular : ContinuousOn (trialFlux a V) (Icc 0 1)
  equation : ∀u∈Ioo (0:ℝ) 1,HasDerivAt (trialFlux a V) (1+4*a*u^2*V u) u
  uv : V 0=0

theorem constant_segment {f:ℝ→ℝ} (c:ContinuousOn f (Icc 0 1))
    (D:∀u∈Ioo (0:ℝ) 1,HasDerivAt f 0 u) {u:ℝ} (h:u∈Icc (0:ℝ) 1):f u=f 0:=by
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.1 (c.mono (Icc_subset_Icc_right h.2))
    (fun t ht=>D t ⟨ht.1,ht.2.trans_le h.2⟩) (intervalIntegrable_const (c:=(0:ℝ)))
  exact sub_eq_zero.mp (by simpa using E.symm)

theorem invariant_c (a:ℝ) {V:ℝ→ℝ} (R:IsRegular a V) :
    ContinuousOn (trialInvariant a V) (Icc 0 1) := by
  have c:Continuous (Z a):=by unfold Z;fun_prop
  have d:Continuous (Tensor.black a):=by unfold Tensor.black;fun_prop
  have f:Continuous (source a):=by unfold source;fun_prop
  exact ((c.continuousOn.mul R.flux_regular).add (continuousOn_const.mul (d.continuousOn.mul R.continuous))).add
    ((continuous_const.sub continuous_id).continuousOn.mul f.continuousOn)

theorem invariant_d {a u:ℝ} (an:0≤a) {V:ℝ→ℝ} (R:IsRegular a V) (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (trialInvariant a V) 0 u := by
  have P:HasDerivAt V (deriv V u) u:=(R.exterior u h).hasDerivAt
  have S:HasDerivAt (fun z:ℝ=>(1-z)*source a z) (-Z a u) u:=by
    apply (forced_source_primitive a u).neg.congr_of_eventuallyEq
    filter_upwards with t;simp only [Pi.neg_apply,neg_mul,neg_neg]
  apply ((((Z_derivative a u).fun_mul (R.equation u h)).fun_add (((black_derivative a u).fun_mul P).const_mul (k a))).fun_add S).congr_deriv
  unfold trialFlux;linear_combination (norm:=ring) V u*(zero_mode_equation an u)

theorem recovered_invariant {a u:ℝ} (an:0≤a) {V:ℝ→ℝ} (R:IsRegular a V) (h:u∈Icc (0:ℝ) 1):
    trialInvariant a V u=0 := by
  have E:=constant_segment (invariant_c a R) (fun x hx=>invariant_d an R hx) h
  have F:=constant_segment (invariant_c a R) (fun x hx=>invariant_d an R hx) (show (1:ℝ)∈Icc (0:ℝ) 1 by simp)
  rw [←F] at E;simpa [trialInvariant,trialFlux,Tensor.black] using E

theorem unique_regular_vector {a:ℝ} (an:0≤a) (hot:a<3) {V:ℝ→ℝ} (R:IsRegular a V) :
    EqOn V (A a) (Icc 0 1) := by
  let G:=fun u=>(V u-A a u)/Z a u
  have zc:Continuous (Z a):=by unfold Z;fun_prop
  have c:ContinuousOn G (Icc 0 1):=(R.continuous.sub (gauge_continuous an hot).continuousOn).div zc.continuousOn
    (fun u hu=>(zero_mode_positive an hot hu).ne')
  have D (u:ℝ) (h:u∈Ioo (0:ℝ) 1):HasDerivAt G 0 u:=by
    have m:=Ioo_subset_Icc_self h
    have W:=wronskian an hot m;have T:=recovered_invariant an R m
    have f:Tensor.black a u≠0:=by rw [Tensor.factor];exact mul_ne_zero (sub_pos.mpr h.2).ne' (Tensor.regularizer_positive hot m).ne'
    have J:Z a u*(deriv V u-deriv (A a) u)+k a*(V u-A a u)=0:=by
      apply mul_left_cancel₀ f;rw [mul_zero];unfold trialInvariant trialFlux at T;linear_combination (norm:=ring) T-W
    apply (((R.exterior u h).hasDerivAt.fun_sub (gauge_derivative an hot m).differentiableAt.hasDerivAt).fun_div (Z_derivative a u) (zero_mode_positive an hot m).ne').congr_deriv
    apply div_eq_zero_iff.mpr;left;linear_combination (norm:=ring) J
  intro u hu;have E:=constant_segment c D hu;unfold G at E
  rw [R.uv,vanishing_source,sub_self,zero_div] at E
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp E).resolve_right (zero_mode_positive an hot hu).ne')

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector
