import AdS4CFT3.HydroElectricRNFiniteKExtremalShearThresholdStatic
import AdS4CFT3.HydroElectricRNFiniteKExtremalHomogeneousTensorUV
/-!
# Exact extremal homogeneous shear source identity through threshold

The actual horizon-unit shear master satisfies the exact
Wronskian identity with its zero-frequency solution u:
Y_s(0)=2s(1−∫₀¹Y_s(u)du). The uniform threshold action
therefore supplies a genuinely nonsingular normalized source
factor, even though the unnormalized Dirichlet source has
a zero at s=0. Its static value is exactly one, with no
unjustified frequency derivative at the extremal throat.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

theorem shear_threshold_selected_single {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    SingleSolves s (w 3 s) (load 3 0 (c0 3)) 1 (shearThresholdSelected 1 s):=by
  have A:=shear_threshold_selected_spec 1 S
  refine ⟨A.continuous,?_⟩
  intro x X
  rw [←shear_threshold_actual_single S s0 A.continuous X]
  exact A.equation x X

def shearThresholdIncoming (s:ℂ):ℝ→ℂ:=reverseField (shearThresholdSelected 1 s)
def shearThresholdIncomingD (s:ℂ):ℝ→ℂ:=axialReverseSlope 0 (c0 3) s 1 (shearThresholdSelected 1 s)
def shearThresholdSourceFactor (s:ℂ):ℂ:=2*(1-∫u in (0:ℝ)..1,shearThresholdIncoming s u)

theorem shear_threshold_actual_regular {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    RegularEF 3 0 (c0 3) s (shearThresholdIncoming s) (shearThresholdIncomingD s):=
  axial_actual_regular S s0 (shear_threshold_selected_single S s0)

lemma shear_threshold_incoming_tip {s:ℂ} (S:s∈closedRight):
    shearThresholdIncoming s 1=1:=by
  unfold shearThresholdIncoming reverseField
  rw [sub_self]
  exact shear_threshold_horizon (shear_threshold_selected_spec 1 S)

lemma shear_static_Wronskian_deriv {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 (c0 3) s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (fun x=>(f 3 x:ℂ)*((x:ℂ)*D x-Y x)) (2*s*(u:ℂ)*D u) u:=by
  obtain ⟨Z,YD,ZD,E⟩:=A.equation u U
  have T:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have F:HasDerivAt (fun x:ℝ=>(f 3 x:ℂ)) (fp 3 u:ℂ) u:=(fp_is_deriv 3 u).ofReal_comp
  apply (F.fun_mul ((T.fun_mul ZD).fun_sub YD)).congr_deriv
  have H:(fp 3 u:ℂ)=(u:ℂ)*(V 3 0 (c0 3) u:ℂ):=by
    unfold fp V c0
    push_cast
    ring
  linear_combination (norm:=ring) (u:ℂ)*E-Y u*H

theorem shear_source_Wronskian_identity {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF 3 0 (c0 3) s Y D):
    Y 0=2*s*(Y 1-∫u in (0:ℝ)..1,Y u):=by
  have X:ContinuousOn (fun u:ℝ=>(u:ℂ)) (Icc 0 1):=Complex.continuous_ofReal.continuousOn
  have F:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)) (Icc 0 1):=fun u _=>(fp_is_deriv 3 u).ofReal_comp.continuousAt.continuousWithinAt
  have P:ContinuousOn (fun u:ℝ=>(f 3 u:ℂ)*((u:ℂ)*D u-Y u)) (Icc 0 1):=
    F.mul ((X.mul A.slopeC).sub A.fieldC)
  have C:ContinuousOn (fun u:ℝ=>2*s*((u:ℂ)*D u)) (Icc 0 1):=continuousOn_const.mul (X.mul A.slopeC)
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one P
    (fun u U=> (shear_static_Wronskian_deriv A U).congr_deriv (by ring)) (C.intervalIntegrable_of_Icc zero_le_one)
  simp only [f,zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),mul_zero,sub_zero,add_zero,
    one_pow,ofReal_one,ofReal_zero,one_mul,zero_sub,zero_mul,sub_neg_eq_add,zero_add] at E
  have B:ContinuousOn (fun u:ℝ=>(u:ℂ)*Y u) (Icc 0 1):=X.mul A.fieldC
  have D':ContinuousOn (fun u:ℝ=>Y u+(u:ℂ)*D u) (Icc 0 1):=A.fieldC.add (X.mul A.slopeC)
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one B
    (fun u U=>by
      obtain ⟨_,G,_,_⟩:=A.equation u U
      have T:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
      simpa only [one_mul] using T.fun_mul G) (D'.intervalIntegrable_of_Icc zero_le_one)
  have I:IntervalIntegrable (fun u:ℝ=>(u:ℂ)*D u) volume 0 1:=
    (X.mul A.slopeC).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_add (A.fieldC.intervalIntegrable_of_Icc zero_le_one) I] at J
  simp only [ofReal_one,one_mul,ofReal_zero,zero_mul,sub_zero] at J
  rw [intervalIntegral.integral_const_mul] at E
  have T:(∫ u in (0:ℝ)..1, (u:ℂ)*D u)=Y 1-(∫ u in (0:ℝ)..1,Y u):=by linear_combination J
  rw [T] at E
  norm_num at E
  exact E.symm

theorem true_shear_threshold_source_factor {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    shearThresholdIncoming s 0=s*shearThresholdSourceFactor s:=by
  rw [shear_source_Wronskian_identity (shear_threshold_actual_regular S s0),shear_threshold_incoming_tip S]
  unfold shearThresholdSourceFactor
  ring

theorem shear_threshold_source_factor_static:shearThresholdSourceFactor 0=1:=by
  have E:(∫u in (0:ℝ)..1,shearThresholdIncoming 0 u)=(∫u in (0:ℝ)..1,(u:ℂ)):=by
    apply intervalIntegral.integral_congr
    intro u U
    rw [uIcc_of_le (by norm_num:(0:ℝ)≤1)] at U
    unfold shearThresholdIncoming reverseField
    have X:1-u∈Icc (0:ℝ) 1:=FiniteKStability.reverse_maps U
    rw [actual_extremal_shear_threshold_static X]
    unfold shearStaticSeed
    push_cast
    ring
  have I:(∫u in (0:ℝ)..1,(u:ℂ))=(1/2:ℂ):=by
    have T:∀u∈uIcc (0:ℝ) 1,HasDerivAt (fun v:ℝ=>(v:ℂ)^2/2) (u:ℂ) u:=by
      intro u _
      have X:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
      apply ((X.fun_pow 2).div_const 2).congr_deriv
      ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt T (Complex.continuous_ofReal.intervalIntegrable 0 1)
  unfold shearThresholdSourceFactor
  rw [E,I]
  ring

lemma shear_threshold_source_factor_nonzero {s:ℂ} (S:s∈closedRight):
    shearThresholdSourceFactor s≠0:=by
  by_cases Z:s=0
  · subst s;rw [shear_threshold_source_factor_static];exact one_ne_zero
  · have A:=shear_threshold_actual_regular S Z
    intro E
    have Y0:shearThresholdIncoming s 0=0:=by rw [true_shear_threshold_source_factor S Z,E,mul_zero]
    have Q:=axial_arbitrary_regular_unique (by norm_num:0≤(0:ℝ)) homogeneous_tensor_ext_root S Z A (A.scale 0)
      (show shearThresholdIncoming s 0=(fun u=>0*shearThresholdIncoming s u) 0 by simpa only [zero_mul] using Y0)
    have V:=Q (show (1:ℝ)∈Icc 0 1 by norm_num)
    simp only [shear_threshold_incoming_tip S,zero_mul] at V
    exact one_ne_zero V

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
