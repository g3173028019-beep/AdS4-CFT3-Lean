import AdS4CFT3.ThermofieldHRTSmoothTip
import AdS4CFT3.ThermofieldHRTTortoise

/-!
# Anchored mirror halves, finite-cutoff area, and boundary time

Choose the turn at zero interior Schwarzschild coordinate. Advanced
time on the right and retarded time on the left patch the bifurcate
geometry without traversing the Schwarzschild pole in an integral.
The fixed physical asymptotically Poincaré radial defining coordinate is z=ε,
with the radial tip coordinate allowed to vary from sheet to sheet.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT

def cutoffS (ε r : ℝ) := sqrt (1-ε/r)
def delay (α r s : ℝ) := ∫k in (0:ℝ)..s,timeElement α r k
def rightV (α r s : ℝ) := -tortoise α r+delay α r s
def leftU (α r s : ℝ) := -rightV α r s
def cutoffTime (α ε r : ℝ) := rightV α r (cutoffS ε r)+tortoise α ε
def halfArea (α ε r : ℝ) := ∫s in (0:ℝ)..cutoffS ε r,areaElement α r s
def finiteRest (α ε r : ℝ) := ∫s in (0:ℝ)..cutoffS ε r,finiteElement α r s
def renArea (α ε r : ℝ) := halfArea α ε r-1/ε

theorem actual_cut {ε r : ℝ} (E : ε∈Ioo (0:ℝ) 1) (R : 1<r) :
    0<cutoffS ε r ∧ cutoffS ε r<1 ∧ depth r (cutoffS ε r)=ε := by
  have rp := zero_lt_one.trans R
  have Q := (div_lt_one rp).mpr (E.2.trans R)
  have D := div_pos E.1 rp
  have K := sq_sqrt (sub_nonneg.mpr Q.le)
  refine ⟨sqrt_pos.mpr (sub_pos.mpr Q),?_,?_⟩
  · change sqrt (1-ε/r)<1
    nlinarith only [K,D,sqrt_nonneg (1-ε/r)]
  · unfold depth cutoffS; rw [K]; field_simp [rp.ne']; ring

theorem cutoff_depth_floor {ε r s : ℝ} (E : ε∈Ioo (0:ℝ) 1) (R : 1<r) (U : s∈Icc (0:ℝ) (cutoffS ε r)) :
    ε≤depth r s := by
  obtain ⟨_,_,K⟩ := actual_cut E R
  rw [←K]; unfold depth
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (sq_le_sq₀ U.1 (sqrt_nonneg _)|>.2 U.2) _) (zero_lt_one.trans R).le

theorem regular_integrals {α r v : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    (vp : 0≤v) (hi : v<1) :
    IntervalIntegrable (timeElement α r) volume 0 v ∧ IntervalIntegrable (areaElement α r) volume 0 v ∧
      IntervalIntegrable (finiteElement α r) volume 0 v := by
  have H : ∀s∈uIcc (0:ℝ) v,ContinuousAt (timeElement α r) s ∧
      ContinuousAt (areaElement α r) s ∧ ContinuousAt (finiteElement α r) s := by
    rw [uIcc_of_le vp]; intro s U; exact continuous_tip A S R U.1 (U.2.trans_lt hi)
  exact ⟨ContinuousOn.intervalIntegrable (fun s U=>(H s U).1.continuousWithinAt),
    ContinuousOn.intervalIntegrable (fun s U=>(H s U).2.1.continuousWithinAt),
    ContinuousOn.intervalIntegrable (fun s U=>(H s U).2.2.continuousWithinAt)⟩

theorem right_clock_d {α r s : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    (sp : 0≤s) (hi : s<1) : HasDerivAt (rightV α r) (timeElement α r s) s := by
  have W : Continuous (PRoot α r) := by unfold PRoot tipP; fun_prop
  have Z : Continuous (depth r) := by unfold depth; fun_prop
  have B : Continuous (outgoingDen α r) := (continuous_id.mul W).add (continuous_const.mul (Z.pow 2))
  have M : Measurable (timeElement α r) := measurable_const.div (W.measurable.mul B.measurable)
  have T := intervalIntegral.integral_hasDerivAt_right (regular_integrals A S R sp hi).1
    M.aestronglyMeasurable.stronglyMeasurableAtFilter (continuous_tip A S R sp hi).1
  exact T.const_add (-tortoise α r)

theorem clock_reflection (α r : ℝ) :
    rightV α r 0+tortoise α r=0 ∧ leftU α r 0-tortoise α r=0 := by simp [rightV,leftU,delay]

theorem equal_boundary_times (α ε r : ℝ) :
    -(leftU α r (cutoffS ε r)-tortoise α ε)=cutoffTime α ε r := by unfold leftU cutoffTime; ring

theorem reflected_gram (α z V Z : ℝ) : -lapse α z*(-V)^2+2*(-V)*Z=radQ α z V Z := by unfold radQ; ring

theorem cutoff_identity {α ε r : ℝ} (A : 0≤α) (S : α<3) (R : r∈Ioo (1:ℝ) (maxDepth α))
    (E : ε∈Ioo (0:ℝ) 1) :
    renArea α ε r-turnEnergy α r*cutoffTime α ε r=
    finiteRest α ε r-1/ε+turnEnergy α r*(tortoise α r-tortoise α ε) := by
  obtain ⟨sp,hi,_⟩ := actual_cut E R.1
  obtain ⟨T,Y,_⟩ := regular_integrals A S R sp.le hi
  have eq : halfArea α ε r-turnEnergy α r*delay α r (cutoffS ε r)=finiteRest α ε r := by
    unfold halfArea delay finiteRest
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub Y (T.const_mul _)]
    apply intervalIntegral.integral_congr; intro s U; rw [uIcc_of_le sp.le] at U
    exact raw_subtraction A S R U.1 (U.2.trans_lt hi)
  unfold renArea cutoffTime rightV
  linarith only [eq]

#print axioms right_clock_d
#print axioms cutoff_identity
end AdS4CFT3.ThermofieldHRT
