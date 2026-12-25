import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalSingleVolterra
/-!
# Actual global nonzero-frequency extremal ingoing field

The single-integral kernel acts on continuous compact-exterior
paths and is a strict contraction in an auxiliary exponential
norm for every nonzero s. No small radial patch, small
frequency or nonextremal lower bound is assumed.
The resulting continuous field has prescribed horizon
amplitude and is unique on the full exterior.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

variable {M:ℝ} {w V:ℝ→ℂ}

def singleStep (A:Jost.Patch 0 1 1 M w V id) {s:ℂ} (s0:s≠0)
    (H:ℂ) (rate:ℝ) (h:Jost.Path 0 1):Jost.Path 0 1:=
  ⟨fun x=>(H+singleAction s w V (amplify A.width.le rate h) x)/(weight rate 0 x:ℂ),
    (continuous_const.add (single_continuous A s0 (amplify_cont ..)).restrict).div
      ((Complex.continuous_ofReal.comp (weight_cont rate 0)).comp continuous_subtype_val)
      (fun x=>Complex.ofReal_ne_zero.mpr (weight_pos ..).ne')⟩

lemma singleStep_dist (A:Jost.Patch 0 1 1 M w V id) {s:ℂ} (s0:s≠0)
    (H:ℂ) {rate:ℝ} (l:0<rate) (h g:Jost.Path 0 1):
    dist (singleStep A s0 H rate h) (singleStep A s0 H rate g)≤M/(‖s‖*rate)*dist h g:=by
  rw [dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg A.cap (mul_nonneg (norm_nonneg _) l.le))
    (norm_nonneg _))).mpr
  intro x
  change ‖(H+singleAction s w V (amplify A.width.le rate h) x)/(weight rate 0 x:ℂ)-
      (H+singleAction s w V (amplify A.width.le rate g) x)/(weight rate 0 x:ℂ)‖≤_
  rw [←sub_div,add_sub_add_left_eq_sub,←single_sub A s (amplify_cont ..) (amplify_cont ..)]
  exact single_weighted_small A s0 (norm_nonneg _) l x.property
    (fun y Y=>amplify_dist A.width.le rate h g y)

def singleDamping (M:ℝ) (s:ℂ):ℝ:=1+2*M/‖s‖
lemma singleDamping_pos (A:Jost.Patch 0 1 1 M w V id) (s:ℂ):
    0<singleDamping M s:=add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (by norm_num) A.cap) (norm_nonneg _))

lemma singleContracting (A:Jost.Patch 0 1 1 M w V id) {s:ℂ} (s0:s≠0) (H:ℂ):
    ContractingWith (1/2:ℝ≥0) (singleStep A s0 H (singleDamping M s)):=by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g=>?_⟩
  apply (singleStep_dist A s0 H (singleDamping_pos A s) f g).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr s0) (singleDamping_pos A s))).mpr
  unfold singleDamping
  field_simp [norm_ne_zero_iff.mpr s0]
  linarith [norm_pos_iff.mpr s0]

structure SingleSolves (s:ℂ) (w V:ℝ→ℂ) (H:ℂ) (Y:ℝ→ℂ):Prop where
  continuous:Continuous Y
  equation:∀x∈Icc (0:ℝ) 1,Y x=H+singleAction s w V Y x

lemma SingleSolves.horizon {s H:ℂ} {Y:ℝ→ℂ} (A:SingleSolves s w V H Y):
    Y 0=H:=by simpa using A.equation 0 (by norm_num)

theorem single_exists (A:Jost.Patch 0 1 1 M w V id) {s:ℂ} (s0:s≠0) (H:ℂ):
    ∃Y,SingleSolves s w V H Y:=by
  let rate:=singleDamping M s
  let T:=singleStep A s0 H rate
  have C:=singleContracting A s0 H
  let h:Jost.Path 0 1:=C.fixedPoint T
  have fix:T h=h:=C.fixedPoint_isFixedPt
  let Y:=amplify A.width.le rate h
  refine ⟨Y,amplify_cont ..,?_⟩
  intro x X
  have E:=congrArg (fun f:Jost.Path 0 1=>f ⟨x,X⟩) fix
  change (H+singleAction s w V Y x)/(weight rate 0 x:ℂ)=h ⟨x,X⟩ at E
  change (weight rate 0 x:ℂ)*h (projIcc 0 1 A.width.le x)=_
  rw [projIcc_of_mem A.width.le X,←E]
  field_simp [Complex.ofReal_ne_zero.mpr (weight_pos ..).ne']

lemma inner_local {h g:ℝ→ℂ} (E:EqOn h g (Ioc (0:ℝ) 1)):
    inner 0 1 w V h=inner 0 1 w V g:=by
  have e:driving 0 1 w V h=driving 0 1 w V g:=by
    funext x
    unfold driving trim
    split_ifs with X
    · dsimp only;rw [E X]
    · rfl
  unfold Jost.inner
  rw [e]

lemma single_local {s:ℂ} {h g:ℝ→ℂ} (E:EqOn h g (Ioc (0:ℝ) 1)):
    singleAction s w V h=singleAction s w V g:=by
  unfold singleAction
  rw [inner_local (w:=w) (V:=V) E,inner_local (w:=fun _=>1) (V:=V) E]

lemma single_encode_fixed (A:Jost.Patch 0 1 1 M w V id) {s H:ℂ} (s0:s≠0)
    {h:ℝ→ℂ} (S:SingleSolves s w V H h) (rate:ℝ):
    singleStep A s0 H rate (encode 0 1 rate h S.continuous)=encode 0 1 rate h S.continuous:=by
  ext x
  have E:=single_local (s:=s) (w:=w) (V:=V)
    ((amplify_encode S.continuous A.width.le rate).mono Ioc_subset_Icc_self)
  change (H+singleAction s w V _ x)/(weight rate 0 x:ℂ)=h x/(weight rate 0 x:ℂ)
  rw [E,←S.equation x x.property]

theorem single_unique (A:Jost.Patch 0 1 1 M w V id) {s H:ℂ} (s0:s≠0)
    {f g:ℝ→ℂ} (P:SingleSolves s w V H f) (Q:SingleSolves s w V H g):
    EqOn f g (Icc 0 1):=by
  let rate:=singleDamping M s
  have E:=(singleContracting A s0 H).fixedPoint_unique'
    (single_encode_fixed A s0 P rate) (single_encode_fixed A s0 Q rate)
  intro x X
  have j:=congrArg (fun v:Jost.Path 0 1=>v ⟨x,X⟩) E
  change f x/(weight rate 0 x:ℂ)=g x/(weight rate 0 x:ℂ) at j
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (weight_pos ..).ne')).mp j

/-- Physical extremal nonzero-frequency Volterra solution for
either polar root, including the real-frequency axis. -/
theorem physical_single_exists {K c:ℝ} {s:ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0) (H:ℂ):
    ∃Y,SingleSolves s (FiniteKStability.w 3 s) (loadP 3 K c) H Y:=by
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  exact single_exists P s0 H

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
