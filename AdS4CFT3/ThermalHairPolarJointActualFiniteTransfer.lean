import AdS4CFT3.ThermalHairPolarFiniteIdentification
import AdS4CFT3.ThermalHairPolarJointAffineSeedContinuity

/-! # Joint norm continuity of the original finite exterior Cauchy solution

The exact physical weighted Volterra representation and
uniqueness of RadialSolution apply to any existing
finite-radius solution. The same one-center exponential
reweighting makes its operator strictly contractive on
an arbitrary finite slab for nearby parameters, and the
joint affine fixed point estimates now give strong
sup-norm continuity of the actual solution family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Filter Set Frequency
open scoped Topology

variable {a b:ℝ}

def continuousTimes : Coeff a b→L[ℂ]Op (Traj a b):=
  (multiplyMatrixLinear (a:=a) (b:=b)).mkContinuous 1 (fun A=>multiplyMatrixLinear_bound A)

theorem true_joint_finite_family_continuity {X:Type*} [TopologicalSpace X] {x0:X} {ab:a≤b}
    (M:X→Coeff a b) (v:X→V) (P:X→Traj a b)
    (m:ContinuousAt M x0) (init:ContinuousAt v x0)
    (p:∀ᶠ x in 𝓝 x0,RadialSolution ab (M x) (v x) (P x)):
    ContinuousAt P x0:=by
  let σ:=‖M x0‖+1
  have sp:0<σ:=by dsimp [σ];positivity
  let T:=fun x=>(dampIntegral ab sp).comp (times (M x))
  let f:=fun x=>freeState (a:=a) (b:=b) σ (v x)
  let U:=fun x=>restored (-σ) (P x)
  have MC:ContinuousAt (fun x=>times (M x)) x0:=by
    change ContinuousAt (fun x=>(continuousTimes (a:=a) (b:=b)) (M x)) x0
    exact continuousTimes.continuous.continuousAt.comp m
  have TC:ContinuousAt T x0:=continuousAt_const.clm_comp MC
  have FC:ContinuousAt f x0:=(freeState σ).continuous.continuousAt.comp init
  have sm:‖T x0‖<1:=small_center ab sp (fun _=>M x0) 0 (lt_add_one _)
  have E:∀ᶠ x in 𝓝 x0,T x (U x)+f x=U x:=by
    filter_upwards [p] with x hx
    calc T x (U x)+f x=f x+T x (U x):=add_comm _ _
         _=U x:=(hx.gauged_fixed sp).symm
  have UC:ContinuousAt U x0:=joint_affine_seed_fixedpoint_continuity TC.tendsto FC.tendsto sm E E.self_of_nhds
  have restoredC:ContinuousAt (fun x=>restored σ (U x)) x0:=(restored σ).continuous.continuousAt.comp UC
  simpa only [U,gauge_inverse] using restoredC

#print axioms true_joint_finite_family_continuity
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
