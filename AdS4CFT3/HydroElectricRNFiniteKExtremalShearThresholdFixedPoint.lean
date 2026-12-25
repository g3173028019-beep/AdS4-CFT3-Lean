import AdS4CFT3.HydroElectricRNFiniteKExtremalShearThresholdAction
/-!
# Genuine extremal shear threshold fixed point

A single compact weighted contraction (rate 32) works on the
entire closed causal half-plane, including s=0. The solution
is the exact continuous shear Volterra field, not a formal
frequency series. Its global Picard error is uniformly
geometric and its actual source will be analytic in the
open causal half-plane.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

def shearThresholdRate:ℝ:=32

def shearThresholdStep (s:ℂ) (S:s∈closedRight) (H:ℂ) (h:Jost.Path 0 1):Jost.Path 0 1:=
  ⟨fun x=>(H+shearThresholdAction s (amplify threshWidth shearThresholdRate h) x)/(weight shearThresholdRate 0 x:ℂ),
    (continuous_const.add (shear_threshold_radial_continuous S (amplify_cont ..)).restrict).div
      ((Complex.continuous_ofReal.comp (weight_cont shearThresholdRate 0)).comp continuous_subtype_val)
      (fun x=>Complex.ofReal_ne_zero.mpr (weight_pos ..).ne')⟩

lemma shear_threshold_step_dist (s:ℂ) (S:s∈closedRight) (H:ℂ) (h j:Jost.Path 0 1):
    dist (shearThresholdStep s S H h) (shearThresholdStep s S H j)≤(1/2:ℝ)*dist h j:=by
  rw [dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  intro x
  change ‖(H+shearThresholdAction s (amplify threshWidth shearThresholdRate h) x)/(weight shearThresholdRate 0 x:ℂ)-
      (H+shearThresholdAction s (amplify threshWidth shearThresholdRate j) x)/(weight shearThresholdRate 0 x:ℂ)‖≤_
  rw [←sub_div,add_sub_add_left_eq_sub,←shear_threshold_action_sub S (amplify_cont ..) (amplify_cont ..) x.property]
  have A:=shear_threshold_weighted_bound S ((amplify_cont threshWidth shearThresholdRate h).sub
    (amplify_cont threshWidth shearThresholdRate j)) (norm_nonneg (h-j))
    (by norm_num [shearThresholdRate]:0<shearThresholdRate) x.property
    (fun y _=>amplify_dist threshWidth shearThresholdRate h j y)
  norm_num [shearThresholdRate] at A ⊢
  exact A

lemma shear_threshold_contracting (s:ℂ) (S:s∈closedRight) (H:ℂ):
    ContractingWith (1/2:ℝ≥0) (shearThresholdStep s S H):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun h j=>?_⟩
  simpa using shear_threshold_step_dist s S H h j

structure ShearThresholdSolves (s H:ℂ) (Y:ℝ→ℂ):Prop where
  continuous:Continuous Y
  equation:∀x∈Icc (0:ℝ) 1,Y x=H+shearThresholdAction s Y x

def shearThresholdSolution (s:ℂ) (S:s∈closedRight) (H:ℂ):ℝ→ℂ:=
  amplify threshWidth shearThresholdRate ((shear_threshold_contracting s S H).fixedPoint (shearThresholdStep s S H))

theorem shear_threshold_solution_spec (s:ℂ) (S:s∈closedRight) (H:ℂ):
    ShearThresholdSolves s H (shearThresholdSolution s S H):=by
  let h:Jost.Path 0 1:=(shear_threshold_contracting s S H).fixedPoint (shearThresholdStep s S H)
  have fix:shearThresholdStep s S H h=h:=(shear_threshold_contracting s S H).fixedPoint_isFixedPt
  refine ⟨amplify_cont ..,?_⟩
  intro x X
  have E:=congrArg (fun f:Jost.Path 0 1=>f ⟨x,X⟩) fix
  change (H+shearThresholdAction s (shearThresholdSolution s S H) x)/(weight shearThresholdRate 0 x:ℂ)=h ⟨x,X⟩ at E
  change (weight shearThresholdRate 0 x:ℂ)*h (projIcc 0 1 threshWidth x)=_
  rw [projIcc_of_mem threshWidth X,←E]
  field_simp [Complex.ofReal_ne_zero.mpr (weight_pos ..).ne']

lemma shear_threshold_horizon {s H:ℂ} {Y:ℝ→ℂ} (T:ShearThresholdSolves s H Y):Y 0=H:=by
  simpa using T.equation 0 (by norm_num)

def shearThresholdSelected (H:ℂ) (s:ℂ):ℝ→ℂ:=by
  classical
  exact if S:s∈closedRight then shearThresholdSolution s S H else 0

lemma shear_threshold_selected_eq (H:ℂ) {s:ℂ} (S:s∈closedRight):
    shearThresholdSelected H s=shearThresholdSolution s S H:=by
  classical
  unfold shearThresholdSelected;rw [dif_pos S]

lemma shear_threshold_selected_spec (H:ℂ) {s:ℂ} (S:s∈closedRight):
    ShearThresholdSolves s H (shearThresholdSelected H s):=by
  rw [shear_threshold_selected_eq H S]
  exact shear_threshold_solution_spec s S H

lemma shear_threshold_encode_fixed (s:ℂ) (S:s∈closedRight) {H:ℂ} {Y:ℝ→ℂ} (Q:ShearThresholdSolves s H Y):
    shearThresholdStep s S H (encode 0 1 shearThresholdRate Y Q.continuous)=encode 0 1 shearThresholdRate Y Q.continuous:=by
  ext x
  change (H+shearThresholdAction s (amplify threshWidth shearThresholdRate (encode 0 1 shearThresholdRate Y Q.continuous)) x)/
      (weight shearThresholdRate 0 x:ℂ)=Y x/(weight shearThresholdRate 0 x:ℂ)
  rw [shear_threshold_action_local (amplify_encode Q.continuous threshWidth shearThresholdRate) x,←Q.equation x x.property]

theorem shear_threshold_solution_unique (s:ℂ) (S:s∈closedRight) {H:ℂ} {Y Z:ℝ→ℂ}
    (A:ShearThresholdSolves s H Y) (B:ShearThresholdSolves s H Z):EqOn Y Z (Icc 0 1):=by
  have E:=(shear_threshold_contracting s S H).fixedPoint_unique'
    (shear_threshold_encode_fixed s S A) (shear_threshold_encode_fixed s S B)
  intro x X
  have J:=congrArg (fun h:Jost.Path 0 1=>h ⟨x,X⟩) E
  change Y x/(weight shearThresholdRate 0 x:ℂ)=Z x/(weight shearThresholdRate 0 x:ℂ) at J
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (weight_pos ..).ne')).mp J

lemma shear_threshold_step_zero (s:ℂ) (S:s∈closedRight) (H:ℂ) (x:Icc (0:ℝ) 1):
    shearThresholdStep s S H 0 x=H/(weight shearThresholdRate 0 x:ℂ):=by
  change (H+shearThresholdAction s (amplify threshWidth shearThresholdRate 0) x)/(weight shearThresholdRate 0 x:ℂ)=_
  have E:amplify threshWidth shearThresholdRate (0:Jost.Path 0 1)=0:=by
    funext u;unfold amplify Jost.lift;simp
  rw [E]
  simp [shearThresholdAction,thresholdAction,thresholdDriving]

lemma shear_threshold_solution_cap {s H:ℂ} (S:s∈closedRight) {Y:ℝ→ℂ} (Q:ShearThresholdSolves s H Y):
    ∀x∈Icc (0:ℝ) 1,‖Y x‖≤2*‖H‖*weight shearThresholdRate 0 x:=by
  let g:=encode 0 1 shearThresholdRate Y Q.continuous
  have E:shearThresholdStep s S H g=g:=shear_threshold_encode_fixed s S Q
  have K:=shear_threshold_step_dist s S H g 0
  rw [E,dist_eq_norm,dist_zero_right] at K
  have bnd:‖shearThresholdStep s S H 0‖≤‖H‖:=by
    apply (ContinuousMap.norm_le _ (norm_nonneg H)).mpr
    intro x
    rw [shear_threshold_step_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Jost.weight_pos ..)]
    exact div_le_self (norm_nonneg _) (Real.one_le_exp (mul_nonneg (by norm_num [shearThresholdRate]) (sub_nonneg.mpr x.property.1)))
  have B:=norm_le_norm_sub_add g (shearThresholdStep s S H 0)
  have z:‖g‖≤2*‖H‖:=by linarith
  intro x X
  have q:‖Y x/(weight shearThresholdRate 0 x:ℂ)‖≤2*‖H‖:=(g.norm_coe_le_norm ⟨x,X⟩).trans z
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at q
  exact (div_le_iff₀ (weight_pos ..)).mp q

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
