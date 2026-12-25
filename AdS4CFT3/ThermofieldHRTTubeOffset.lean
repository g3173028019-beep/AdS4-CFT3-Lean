import AdS4CFT3.ThermofieldHRTFullBoundary

/-!
# The finite part at the late interior tube

After subtracting Killing energy times physical boundary time, the
renormalized area has a finite limit as r approaches the critical
tube. In particular the time singularity of the raw clocks is *not*
a singularity of the subtracted integrand. Its denominator remains
strictly positive on the closed rectangle ending at the double root.
No UV bound that deteriorates with the cutoff is used in this step.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT
open AdS4CFT3.VaidyaMembrane.Charged

def interiorFloor (α : ℝ) := (1+maxDepth α)/2
def clip (l h x : ℝ) := min h (max l x)
def tubeOffset (α : ℝ) := (∫s in (0:ℝ)..1,UVFinite α (maxDepth α) s)-1/maxDepth α+
  vEnt α*tortoise α (maxDepth α)

theorem clip_in {l h : ℝ} (L : l≤h) (x : ℝ) : clip l h x∈Icc l h :=
  ⟨le_min L (le_max_left _ _),min_le_left _ _⟩

theorem clip_eq {l h x : ℝ} (X : x∈Icc l h) : clip l h x=x := by simp [clip,max_eq_right X.1,min_eq_right X.2]

theorem clip_cont (l h : ℝ) : Continuous (clip l h) := continuous_const.min (continuous_const.max continuous_id)

theorem positive_closed_energy {α r : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioc (1:ℝ) (maxDepth α)) : 0<turnEnergy α r := by
  rcases R.2.lt_or_eq with low|rfl
  · exact (physical_turn_energy A S ⟨R.1,low⟩).1
  · rw [energy_endpoint A]; exact (strict_speed_hierarchy A S).1

theorem denominator_at_double_root {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioc (1:ℝ) (maxDepth α))
    (U : s∈Icc (0:ℝ) 1) : 0<outgoingDen α r s := by
  rcases U.2.lt_or_eq with lo|rfl
  · exact add_pos_of_nonneg_of_pos (mul_nonneg U.1 (sqrt_nonneg _))
      (mul_pos (positive_closed_energy A S R) (sq_pos_of_pos (positive_depth (zero_lt_one.trans R.1) U.1 lo)))
  · rw [(boundary_tip_values (α:=α) (zero_lt_one.trans R.1)).2.2.1]; norm_num

theorem joint_UV_at {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioc (1:ℝ) (maxDepth α)) (U : s∈Icc (0:ℝ) 1) :
    ContinuousAt (fun q:ℝ×ℝ=>UVFinite α q.1 q.2) (r,s) := by
  have E : ContinuousAt (fun q:ℝ×ℝ=>turnEnergy α q.1) (r,s) := by
    have H : ContinuousAt (turnEnergy α) r := (potential_d (zero_lt_one.trans R.1) α).continuousAt.sqrt
    exact H.comp (x:=(r,s)) (f:=(Prod.fst : ℝ×ℝ→ℝ)) (g:=turnEnergy α) (continuous_fst : Continuous (Prod.fst : ℝ×ℝ→ℝ)).continuousAt
  have Z : Continuous (fun q:ℝ×ℝ=>depth q.1 q.2) := by unfold depth; fun_prop
  have P : Continuous (fun q:ℝ×ℝ=>PRoot α q.1 q.2) := by unfold PRoot tipP distanceToCritical; fun_prop
  have J : Continuous (fun q:ℝ×ℝ=>1+q.2*PRoot α q.1 q.2) := continuous_const.add (continuous_snd.mul P)
  have B : ContinuousAt (fun q:ℝ×ℝ=>outgoingDen α q.1 q.2) (r,s) :=
    (continuous_snd.mul P).continuousAt.add (E.mul (Z.pow 2).continuousAt)
  have N : ContinuousAt (fun q:ℝ×ℝ=>UVNumerator α q.1 q.2) (r,s) :=
    ((continuous_const.mul Z).continuousAt.sub ((continuousAt_const.add (E.pow 2)).mul (Z.pow 2).continuousAt)).sub (E.mul J.continuousAt)
  have H := denominator_at_double_root A S R U
  have k : 0<1+s*PRoot α r s := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg U.1 (sqrt_nonneg _))
  exact (((continuous_const.mul continuous_fst).mul continuous_snd).continuousAt.mul N).div
    (J.continuousAt.mul B) (mul_pos k H).ne'

theorem residual_limit {α : ℝ} (A : 0≤α) (S : α<3) :
    Tendsto (fun r=>∫s in (0:ℝ)..1,UVFinite α r s) (𝓝[<] (maxDepth α))
      (𝓝 (∫s in (0:ℝ)..1,UVFinite α (maxDepth α) s)) := by
  let m:=interiorFloor α
  let h:=maxDepth α
  have Z := (max_depth_properties A S).1
  have mpos : 1<m := by dsimp [m,interiorFloor]; linarith
  have sep : m<h := by dsimp [m,interiorFloor,h]; linarith
  let F := fun r s:ℝ=>UVFinite α (clip m h r) (clip 0 1 s)
  have cont : Continuous (Function.uncurry F) := by
    apply continuous_iff_continuousAt.mpr; rintro ⟨r,s⟩
    have R:=clip_in sep.le r; have U:=clip_in zero_le_one s
    have J : Continuous (fun x:ℝ×ℝ=>(clip m h x.1,clip 0 1 x.2)) :=
      ((clip_cont m h).comp (continuous_fst : Continuous (Prod.fst : ℝ×ℝ→ℝ))).prodMk
        ((clip_cont 0 1).comp (continuous_snd : Continuous (Prod.snd : ℝ×ℝ→ℝ)))
    have C := joint_UV_at (r:=clip m h r) (s:=clip 0 1 s) A S ⟨mpos.trans_le R.1,R.2⟩ U
    exact C.comp (x:=(r,s)) (g:=fun q:ℝ×ℝ=>UVFinite α q.1 q.2) (f:=fun x:ℝ×ℝ=>(clip m h x.1,clip 0 1 x.2)) (J.continuousAt (x:=(r,s)))
  have same {r : ℝ} (R : r∈Icc m h) :
      (∫s in (0:ℝ)..1,F r s)=∫s in (0:ℝ)..1,UVFinite α r s := by
    apply intervalIntegral.integral_congr; intro s U; rw [uIcc_of_le zero_le_one] at U
    change UVFinite α (clip m h r) (clip 0 1 s)=_; rw [clip_eq R,clip_eq U]
  have T := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) cont 0 1).continuousAt (x:=h)
  have K := T.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio h))
  rw [same ⟨sep.le,le_rfl⟩] at K
  apply K.congr'; filter_upwards [Ioo_mem_nhdsLT sep] with r R
  exact same (Ioo_subset_Icc_self R)

theorem subtracted_tube_limit {α : ℝ} (A : 0≤α) (S : α<3) :
    Tendsto (fun r=>physicalArea α r-turnEnergy α r*physicalTime α r) (𝓝[<] (maxDepth α)) (𝓝 (tubeOffset α)) := by
  have D : Tendsto (fun r:ℝ=>1/r) (𝓝[<] (maxDepth α)) (𝓝 (1/maxDepth α)) :=
    (continuousAt_const.div continuousAt_id (zero_lt_one.trans (max_depth_properties A S).1).ne').continuousWithinAt
  have K := ((residual_limit A S).sub D).add ((turn_energy_limit A S).mul (finite_matching_constant A S))
  apply K.congr; intro r; exact (physical_subtraction α r).symm

#print axioms residual_limit
#print axioms subtracted_tube_limit
end AdS4CFT3.ThermofieldHRT
