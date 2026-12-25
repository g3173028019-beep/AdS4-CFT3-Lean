import AdS4CFT3.ThermofieldHRTTurning

/-!
# A genuinely smooth spacelike throat tip for the two-sided HRT sheet

Resolve the simple radial turning root using z=r(1−s²). Ingoing EF
time and proper area densities are regular at s=0; the tangent there
is nonzero in the time direction and has zero radial component. The
Grammian and Killing charge below are computed from the unscaled
geometry including that point. No limiting division by s occurs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT

def depth (r s : ℝ) := r*(1-s^2)
def PRoot (α r s : ℝ) := sqrt (tipP α r s)
def outgoingDen (α r s : ℝ) := s*PRoot α r s+turnEnergy α r*(depth r s)^2
def timeElement (α r s : ℝ) := 2*r/(PRoot α r s*outgoingDen α r s)
def areaElement (α r s : ℝ) := 2*r/(depth r s^2*PRoot α r s)
def finiteElement (α r s : ℝ) := 2*r*s/(depth r s^2*outgoingDen α r s)

theorem depth_d (r s : ℝ) : HasDerivAt (depth r) (-2*r*s) s := by
  apply ((((hasDerivAt_id' s).fun_pow 2).const_sub 1).const_mul r).congr_deriv; ring

theorem positive_depth {r s : ℝ} (rp : 0<r) (sp : 0≤s) (hi : s<1) : 0<depth r s :=
  mul_pos rp (sub_pos.mpr (pow_lt_one₀ sp hi (by decide : (2:ℕ)≠0)))

theorem tip_quantities {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (sp : 0≤s) (hi : s<1) :
    0<depth r s ∧ 0<PRoot α r s ∧ 0<outgoingDen α r s := by
  have Z := positive_depth (zero_lt_one.trans R.1) sp hi
  have P : 0<PRoot α r s := sqrt_pos.mpr (ordinary_tip_positive A S R ⟨sp,hi.le⟩)
  exact ⟨Z,P,add_pos_of_nonneg_of_pos (mul_nonneg sp P.le) (mul_pos (physical_turn_energy A S R).1 (sq_pos_of_pos Z))⟩

theorem resolved_lapse {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α)) (U : s∈Icc (0:ℝ) 1) :
    lapse α (depth r s)=(s*PRoot α r s)^2-(turnEnergy α r*depth r s^2)^2 := by
  have F := tip_factor (zero_lt_one.trans R.1) (physical_turn_energy A S R).2 s
  change lapse α (depth r s)+turnEnergy α r^2*depth r s^4=s^2*tipP α r s at F
  rw [mul_pow,show PRoot α r s^2=tipP α r s from sq_sqrt (ordinary_tip_positive A S R U).le]
  linarith only [F]

theorem true_tip_gram {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    (sp : 0≤s) (hi : s<1) :
    radQ α (depth r s) (timeElement α r s) (-2*r*s)=(2*r/PRoot α r s)^2 := by
  obtain ⟨_,P,B⟩ := tip_quantities A S R sp hi
  have F := resolved_lapse A S R ⟨sp,hi.le⟩
  unfold radQ timeElement; rw [F]
  change -((s*PRoot α r s)^2-(turnEnergy α r*depth r s^2)^2)*(2*r/(PRoot α r s*outgoingDen α r s))^2-
    2*(2*r/(PRoot α r s*outgoingDen α r s))*(-2*r*s)=(2*r/PRoot α r s)^2
  field_simp [P.ne',B.ne']; unfold outgoingDen; ring

theorem tip_area_and_charge {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    (sp : 0≤s) (hi : s<1) :
    areaRate α (depth r s) (timeElement α r s) (-2*r*s)=areaElement α r s ∧
    energy α (depth r s) (timeElement α r s) (-2*r*s)= -turnEnergy α r := by
  obtain ⟨Z,P,B⟩ := tip_quantities A S R sp hi
  have F := resolved_lapse A S R ⟨sp,hi.le⟩
  have rp:=zero_lt_one.trans R.1
  unfold areaRate energy
  rw [true_tip_gram A S R sp hi,sqrt_sq (by positivity)]
  constructor
  · unfold areaElement; ring
  · rw [F]; unfold timeElement
    field_simp [P.ne',B.ne',Z.ne',rp.ne']; unfold outgoingDen; ring

theorem raw_subtraction {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    (sp : 0≤s) (hi : s<1) :
    areaElement α r s-turnEnergy α r*timeElement α r s=finiteElement α r s := by
  obtain ⟨Z,P,B⟩ := tip_quantities A S R sp hi
  unfold areaElement timeElement finiteElement
  field_simp [P.ne',B.ne',Z.ne']; unfold outgoingDen; ring

theorem continuous_tip {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    (sp : 0≤s) (hi : s<1) :
    ContinuousAt (timeElement α r) s ∧ ContinuousAt (areaElement α r) s ∧ ContinuousAt (finiteElement α r) s := by
  obtain ⟨Z,P,B⟩ := tip_quantities A S R sp hi
  have W : Continuous (PRoot α r) := by unfold PRoot tipP; fun_prop
  have D : Continuous (depth r) := by unfold depth; fun_prop
  have F : Continuous (outgoingDen α r) := (continuous_id.mul W).add (continuous_const.mul (D.pow 2))
  exact ⟨continuousAt_const.div (W.mul F).continuousAt (mul_pos P B).ne',
    continuousAt_const.div ((D.pow 2).mul W).continuousAt (mul_pos (sq_pos_of_pos Z) P).ne',
    (continuous_const.mul continuous_id).continuousAt.div ((D.pow 2).mul F).continuousAt (mul_pos (sq_pos_of_pos Z) B).ne'⟩

#print axioms tip_area_and_charge
#print axioms raw_subtraction
end AdS4CFT3.ThermofieldHRT
