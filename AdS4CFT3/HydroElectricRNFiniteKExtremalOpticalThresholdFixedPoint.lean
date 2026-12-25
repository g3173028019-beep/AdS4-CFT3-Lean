import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdAction
/-!
# Genuine global extremal partner solution, uniformly through zero frequency

A single compact weighted contraction (rate 16) works on the
entire closed causal half-plane, including s=0. The solution
is the exact continuous partner Volterra field, not a formal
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

def threshWidth:(0:ℝ)≤1:=by norm_num
def thresholdRate:ℝ:=16

def thresholdStep (s:ℂ) (S:s∈closedRight) (H:ℂ) (h:Jost.Path 0 1):Jost.Path 0 1:=
  ⟨fun x=>(H+thresholdAction s (amplify threshWidth thresholdRate h) x)/(weight thresholdRate 0 x:ℂ),
    (continuous_const.add (threshold_action_radial_continuous S (amplify_cont ..)).restrict).div
      ((Complex.continuous_ofReal.comp (weight_cont thresholdRate 0)).comp continuous_subtype_val)
      (fun x=>Complex.ofReal_ne_zero.mpr (weight_pos ..).ne')⟩

lemma threshold_step_dist (s:ℂ) (S:s∈closedRight) (H:ℂ) (h j:Jost.Path 0 1):
    dist (thresholdStep s S H h) (thresholdStep s S H j)≤(1/2:ℝ)*dist h j:=by
  rw [dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  intro x
  change ‖(H+thresholdAction s (amplify threshWidth thresholdRate h) x)/(weight thresholdRate 0 x:ℂ)-
      (H+thresholdAction s (amplify threshWidth thresholdRate j) x)/(weight thresholdRate 0 x:ℂ)‖≤_
  rw [←sub_div,add_sub_add_left_eq_sub,←threshold_action_linear_sub S (amplify_cont ..) (amplify_cont ..) x.property]
  have A:=threshold_action_weighted_bound S ((amplify_cont threshWidth thresholdRate h).sub
    (amplify_cont threshWidth thresholdRate j)) (norm_nonneg (h-j))
    (by norm_num [thresholdRate]:0<thresholdRate) x.property
    (fun y _=>amplify_dist threshWidth thresholdRate h j y)
  norm_num [thresholdRate] at A ⊢
  exact A

lemma threshold_contracting (s:ℂ) (S:s∈closedRight) (H:ℂ):
    ContractingWith (1/2:ℝ≥0) (thresholdStep s S H):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun h j=>?_⟩
  simpa using threshold_step_dist s S H h j

structure ThresholdSolves (s H:ℂ) (Y:ℝ→ℂ):Prop where
  continuous:Continuous Y
  equation:∀x∈Icc (0:ℝ) 1,Y x=H+thresholdAction s Y x

def thresholdSolution (s:ℂ) (S:s∈closedRight) (H:ℂ):ℝ→ℂ:=
  amplify threshWidth thresholdRate ((threshold_contracting s S H).fixedPoint (thresholdStep s S H))

theorem threshold_solution_spec (s:ℂ) (S:s∈closedRight) (H:ℂ):
    ThresholdSolves s H (thresholdSolution s S H):=by
  let h:Jost.Path 0 1:=(threshold_contracting s S H).fixedPoint (thresholdStep s S H)
  have fix:thresholdStep s S H h=h:=(threshold_contracting s S H).fixedPoint_isFixedPt
  refine ⟨amplify_cont ..,?_⟩
  intro x X
  have E:=congrArg (fun f:Jost.Path 0 1=>f ⟨x,X⟩) fix
  change (H+thresholdAction s (thresholdSolution s S H) x)/(weight thresholdRate 0 x:ℂ)=h ⟨x,X⟩ at E
  change (weight thresholdRate 0 x:ℂ)*h (projIcc 0 1 threshWidth x)=_
  rw [projIcc_of_mem threshWidth X,←E]
  field_simp [Complex.ofReal_ne_zero.mpr (weight_pos ..).ne']

lemma threshold_horizon {s H:ℂ} {Y:ℝ→ℂ} (T:ThresholdSolves s H Y):Y 0=H:=by
  simpa using T.equation 0 (by norm_num)

def thresholdSelected (H:ℂ) (s:ℂ):ℝ→ℂ:=by
  classical
  exact if S:s∈closedRight then thresholdSolution s S H else 0

lemma threshold_selected_eq (H:ℂ) {s:ℂ} (S:s∈closedRight):
    thresholdSelected H s=thresholdSolution s S H:=by
  classical
  unfold thresholdSelected;rw [dif_pos S]

lemma threshold_selected_spec (H:ℂ) {s:ℂ} (S:s∈closedRight):
    ThresholdSolves s H (thresholdSelected H s):=by
  rw [threshold_selected_eq H S]
  exact threshold_solution_spec s S H

lemma threshold_action_local {s:ℂ} {h j:ℝ→ℂ} (E:EqOn h j (Icc 0 1)) (x:ℝ):
    thresholdAction s h x=thresholdAction s j x:=by
  unfold thresholdAction
  apply intervalIntegral.integral_congr
  intro y Y
  rw [uIcc_of_le threshWidth] at Y
  unfold thresholdDriving
  rw [E Y]

lemma threshold_encode_fixed (s:ℂ) (S:s∈closedRight) {H:ℂ} {Y:ℝ→ℂ} (Q:ThresholdSolves s H Y):
    thresholdStep s S H (encode 0 1 thresholdRate Y Q.continuous)=encode 0 1 thresholdRate Y Q.continuous:=by
  ext x
  change (H+thresholdAction s (amplify threshWidth thresholdRate (encode 0 1 thresholdRate Y Q.continuous)) x)/
      (weight thresholdRate 0 x:ℂ)=Y x/(weight thresholdRate 0 x:ℂ)
  rw [threshold_action_local (amplify_encode Q.continuous threshWidth thresholdRate) x,←Q.equation x x.property]

theorem threshold_solution_unique (s:ℂ) (S:s∈closedRight) {H:ℂ} {Y Z:ℝ→ℂ}
    (A:ThresholdSolves s H Y) (B:ThresholdSolves s H Z):EqOn Y Z (Icc 0 1):=by
  have E:=(threshold_contracting s S H).fixedPoint_unique'
    (threshold_encode_fixed s S A) (threshold_encode_fixed s S B)
  intro x X
  have J:=congrArg (fun h:Jost.Path 0 1=>h ⟨x,X⟩) E
  change Y x/(weight thresholdRate 0 x:ℂ)=Z x/(weight thresholdRate 0 x:ℂ) at J
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (weight_pos ..).ne')).mp J

lemma threshold_step_zero (s:ℂ) (S:s∈closedRight) (H:ℂ) (x:Icc (0:ℝ) 1):
    thresholdStep s S H 0 x=H/(weight thresholdRate 0 x:ℂ):=by
  change (H+thresholdAction s (amplify threshWidth thresholdRate 0) x)/(weight thresholdRate 0 x:ℂ)=_
  have E:amplify threshWidth thresholdRate (0:Jost.Path 0 1)=0:=by
    funext u;unfold amplify Jost.lift;simp
  rw [E]
  simp [thresholdAction,thresholdDriving]

lemma threshold_solution_cap {s H:ℂ} (S:s∈closedRight) {Y:ℝ→ℂ} (Q:ThresholdSolves s H Y):
    ∀x∈Icc (0:ℝ) 1,‖Y x‖≤2*‖H‖*weight thresholdRate 0 x:=by
  let g:=encode 0 1 thresholdRate Y Q.continuous
  have E:thresholdStep s S H g=g:=threshold_encode_fixed s S Q
  have K:=threshold_step_dist s S H g 0
  rw [E,dist_eq_norm,dist_zero_right] at K
  have bnd:‖thresholdStep s S H 0‖≤‖H‖:=by
    apply (ContinuousMap.norm_le _ (norm_nonneg H)).mpr
    intro x
    rw [threshold_step_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Jost.weight_pos ..)]
    exact div_le_self (norm_nonneg _) (Real.one_le_exp (mul_nonneg (by norm_num [thresholdRate]) (sub_nonneg.mpr x.property.1)))
  have B:=norm_le_norm_sub_add g (thresholdStep s S H 0)
  have z:‖g‖≤2*‖H‖:=by linarith
  intro x X
  have q:‖Y x/(weight thresholdRate 0 x:ℂ)‖≤2*‖H‖:=(g.norm_coe_le_norm ⟨x,X⟩).trans z
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at q
  exact (div_le_iff₀ (weight_pos ..)).mp q

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
